#!/usr/bin/env python3
"""Golden values (ROADMAP M8.4): check the numerical code against numbers proved in Lean.

Expected values with a Lean name next to them are exact theorems in `HolographicUniverse/Golden.lean`
(or the file named). The `sound` tests are analytical and numerical checks of a law that is not
formalized. If one of the Lean tests fails, the Python code and the Lean formulas disagree.

Usage (from phenomenology/):  uv run python tests/test_golden.py     (or: uv run pytest tests)
"""
import importlib.util
import math
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent.parent


def _load(rel):
    spec = importlib.util.spec_from_file_location(Path(rel).stem, HERE / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


jeans = _load("p1_jeans/jeans_tilt.py")
cascade = _load("p2_cascade/cascade_tilt.py")


def dlog(f, x, h=1e-4):
    """d ln f / d ln x, by a central difference."""
    return (np.log(f(x * np.exp(h))) - np.log(f(x * np.exp(-h)))) / (2 * h)


def ddlog(f, x, h=1e-3):
    """d² ln f / d ln x², by a central difference."""
    return (np.log(f(x * np.exp(h))) - 2 * np.log(f(x)) + np.log(f(x * np.exp(-h)))) / h**2


def close(a, b, tol):
    assert abs(a - b) <= tol, f"{a} != {b} (tol {tol})"


# --- P1, Jeans (Jeans.lean, Golden.lean) -------------------------------------------------------

def test_jeans_bulk_ratio():
    """runningIndex_jeans: alpha_s / (n_s - 1) = 1 + 1/(1 - y^2) = 41/16 at y = 3/5."""
    close(jeans.bulk_ratio(0.6), 41 / 16, 1e-14)


def test_jeans_unprojected():
    """golden_jeans_tilt, golden_jeans_running: tau = 1, y = 3/5 -> -9/10 and -369/160."""
    F = lambda y: np.exp(2 * 1.0 * np.sqrt(1 - y * y))
    close(dlog(F, 0.6), -9 / 10, 1e-7)
    close(ddlog(F, 0.6), -369 / 160, 1e-5)


def test_jeans_growth_matches_large_tau_form():
    """The cosh^2(tau s) growth has the same log-slope as e^{2 tau s} for large tau."""
    tau = 30.0
    slope = jeans.zgrowth(0.6, tau) / jeans.growth(0.6, tau)
    close(slope, -2 * tau * 0.36 / 0.8, 1e-10)


def test_jeans_projected_above():
    """jeansProjected_of_one_le, golden_jeansProjected: I(6/5) = pi/2 and n_s = 1, any tau (cutoff law)."""
    for tau in (0.2, 1.0, 5.0):
        close(jeans._integrate(lambda z: jeans.growth(z, tau), 1.2), math.pi / 2, 1e-10)
        close(jeans.tilt(1.2, tau, "cutoff"), 0.0, 1e-14)


def test_jeans_budget():
    """tendsto_jeansProjected_zero: I(y) -> (pi/2) cosh^2 tau as y -> 0 (cutoff law)."""
    for tau in (0.188, 1.0):
        close(jeans._integrate(lambda z: jeans.growth(z, tau), 1e-4), math.pi / 2 * math.cosh(tau) ** 2, 1e-6)


def test_fluid_growth():
    """fluidGrowth: cosh^2 at z = 3/5, cos^2 at z = 5/4, and z F' is the log-derivative."""
    F, D = jeans.fluid(np.array([0.6, 1.25, 1.0]), 1.0)
    close(F[0], math.cosh(0.8) ** 2, 1e-14)
    close(F[1], math.cos(0.75) ** 2, 1e-14)
    close(F[2], 1.0, 1e-14)
    for i, z in enumerate((0.6, 1.25)):
        num = (jeans.fluid(z * np.exp(1e-5), 1.0)[0] - jeans.fluid(z * np.exp(-1e-5), 1.0)[0]) / 2e-5
        close(D[i], num, 1e-8)


def test_fluid_infrared():
    """fluidProjected_zero: I(0) = (pi/2) cosh^2 tau."""
    for tau in (0.188, 1.0):
        close(jeans.spectrum(1e-6, tau)[0], math.pi / 2 * math.cosh(tau) ** 2, 1e-9)


def test_fluid_ultraviolet():
    """tendsto_fluidProjected_atTop: I(y) -> pi/4. Stationary phase gives the envelope of the
    remainder, (1/2) sqrt(pi/(tau y))."""
    for y in (10.0, 40.0, 160.0):
        dev = max(abs(jeans.spectrum(y * f, 1.0)[0] - math.pi / 4) for f in np.linspace(1, 1.1, 40))
        close(dev / (0.5 * math.sqrt(math.pi / y)), 1.0, 0.06)


def test_fluid_below_cutoff():
    """fluidProjected_lt: I(y) < pi/2 for y >= 1, where the cutoff law gives pi/2."""
    for tau in (0.188, 1.0, 3.0):
        for y in (1.0, 1.5, 4.0):
            assert jeans.spectrum(y, tau)[0] < math.pi / 2


def test_sound_growth():
    """Sound-wave start: F = C^2 + z^2 S^2 with C, S the two solutions of delta'' = (1 - z^2) delta;
    the series near z = 1 joins on; z F' is the log-derivative."""
    F, _ = jeans.sound(np.array([0.6, 1.25, 1.0]), 1.0)
    close(F[0], math.cosh(0.8) ** 2 + 0.36 * (math.sinh(0.8) / 0.8) ** 2, 1e-14)
    close(F[1], math.cos(0.75) ** 2 + 1.5625 * (math.sin(0.75) / 0.75) ** 2, 1e-14)
    close(F[2], 2.0, 1e-14)
    for z in (0.6, 0.9995, 0.99951, 1.0, 1.25, 4.0):
        z = np.array([z])
        num = (jeans.sound(z * np.exp(1e-4), 1.0)[0] - jeans.sound(z * np.exp(-1e-4), 1.0)[0]) / 2e-4
        close(jeans.sound(z, 1.0)[1][0], num[0], 1e-6)


def test_sound_ends():
    """Sound-wave start: I(0) = (pi/2) cosh^2 tau and I(inf) = pi/2, so the total tilt is
    -2 ln cosh tau."""
    for tau in (0.223, 1.0):
        close(jeans.spectrum(1e-6, tau, "sound")[0], math.pi / 2 * math.cosh(tau) ** 2, 1e-9)
        close(jeans.spectrum(300.0, tau, "sound")[0], math.pi / 2, 1e-4)


def test_sound_matches_benchmarks():
    """Sound-wave start: n_s, alpha_s and the range benchmark can each be within 2 sigma (growth alone);
    from rest, the same point does not match n_s and alpha_s. The closest match is finely tuned."""
    y, tau = 5.32193, 0.24814
    assert jeans.worst(y, tau, "sound") < 1.78
    lo, hi = jeans.width(y, tau, "sound")
    assert lo > 0.01 and hi > 0.1
    close(jeans.width(y, tau, "sound", reach=hi + 1e-3)[1], hi, 1e-5)      # crossing just inside reach
    assert jeans.width(y, tau, "sound", reach=hi - 1e-3)[1] == math.inf    # and just outside
    for b, inside in ((-0.99 * lo, True), (-1.01 * lo, False), (0.99 * hi, True), (1.01 * hi, False)):
        assert (jeans.worst(y * math.exp(b), tau, "sound") < 2) == inside
    assert jeans.chi2(jeans.tilt(y, tau), jeans.running(y, tau)) > 100
    y, tau = 11.9538, 1.4812
    assert jeans.worst(y, tau, "sound") < 1
    assert max(jeans.width(y, tau, "sound")) < 1e-3
    y, tau = 6.39, 0.223
    assert jeans.chi2(jeans.tilt(y, tau, "sound"), jeans.running(y, tau, law="sound")) < 0.1
    assert jeans.chi2(jeans.tilt(y, tau), jeans.running(y, tau)) > 100


def test_drop_cutoff():
    """jeansProjected: for y K_LO/K_PIVOT >= 1 the cutoff spectrum is constant; tendsto_jeansProjected_zero
    gives its value at small y."""
    close(jeans.drop(8.0, 0.188, "cutoff"), 0.0, 1e-9)
    close(jeans.log_power([2.0, 1e-4], 1.0, "cutoff")[1], math.log(math.pi / 2 * math.cosh(1.0) ** 2), 1e-6)


# --- P2, cascade and boost (Cascade.lean, Boost.lean, Golden.lean) -----------------------------

def test_cascade_coefficients():
    """coeff_dust: 3/4 and 9/8 for dust; spatialCoeff_radiation: no change for radiation."""
    close(cascade.spatial_ratio(0.0), 3 / 4, 1e-15)
    close(cascade.newtonian_ratio(0.0), 9 / 8, 1e-15)
    close(cascade.spatial_ratio(0.25), 1.0, 1e-15)


def test_projection_without_growth():
    """integral_univ_inv_one_add_sq_sq: I = pi/2 for F = 1."""
    close(cascade.project(lambda z: 1.0, 0.7), math.pi / 2, 1e-10)


def test_boost_centre():
    """golden_boost_centre_tilt, golden_boost_centre_running: B = 1, q = 2, u = 1."""
    F = lambda z: cascade.boost(z, 1.0, 2.0)
    close(dlog(F, 1.0), -1 / 2, 1e-7)
    close(ddlog(F, 1.0), 0.0, 1e-5)


def test_boost_tail():
    """golden_boost_tilt, golden_boost_running: B = 1, q = 1, u = 2."""
    F = lambda z: cascade.boost(z, 1.0, 1.0)
    close(dlog(F, 2.0), -2 / 9, 1e-7)
    close(ddlog(F, 2.0), 2 / 27, 1e-5)


def test_boost_projected_bound():
    """abs_boostTilt_le: the brane tilt is a weighted average, so |n_s - 1| <= |B| q / 4."""
    for B, q in ((0.2, 1.0), (0.24, 1.5), (0.1, 3.0)):
        for y in (0.1, 0.5, 1.0, 2.0):
            n1, _, _ = cascade.derivs(lambda z: cascade.boost(z, B, q), y)
            assert abs(n1) <= B * q / 4 + 1e-6, (B, q, y, n1)


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print(f"ok  {t.__name__}")
    print(f"{len(tests)} passed")
