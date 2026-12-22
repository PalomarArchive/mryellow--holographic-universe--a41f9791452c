#!/usr/bin/env python3
"""P1: tilt and running from a residual Jeans instability of the bulk atmosphere.

See README.md in this directory for the derivation. In short: the 4D (bulk) density contrast
of the thermal atmosphere obeys delta'' = Gamma_0^2 (1 - z^2) delta with z = K/K_J. After
tau = Gamma_0 * Delta t, with s = sqrt(1 - z^2), its power is multiplied by F(z), which depends on
how the mode starts:

    "fluid"   from rest:            F = cosh^2(tau s);  for z > 1, cos^2(tau sqrt(z^2 - 1)).
    "sound"   from sound waves:    F = 1 + sinh^2(tau s)/s^2;  for z > 1, sin and z^2 - 1.
    "cutoff"  a prescription:       F = cosh^2(tau s) for z <= 1, and F = 1 for z > 1.

"fluid" is fluidGrowth in JeansFluid.lean, where its total tilt is proved. "sound" is an
assumed start: delta and delta' uncorrelated, with P(delta') = c_s^2 K^2 P(delta), as for sound waves in
equilibrium without self-gravity. "cutoff" (jeansGrowthCutoff in Jeans.lean) is not the evolution from
rest. It is kept to show what depended on it.

The brane sees the 4D spectrum through the integral over the fourth momentum component in Eq. (48):

    Delta^2_zeta(k)  propto  I(y) = int dx (1 + x^2)^-2 F(y sqrt(1 + x^2)),   y = k / K_J,

where K_J is the physical Jeans wavenumber at a_b, in comoving units. Then

    n_s - 1 = d ln I / d ln y,   alpha_s = d n_s / d ln y.

The thermal factor M(k sqrt(1+x^2)/(a_b T_b)) is left out, so this is the tilt of the growth alone. On
the brane its own tilt is about 0.074 kappa^2 for small kappa: about 1e-4 at the Jeans scale
(kappa_J = 0.044), but about 0.005 at k = 6 k_J and 0.02 at k = 12 k_J, where the sound-wave start matches Planck.

Usage:  uv run python p1_jeans/jeans_tilt.py      (from phenomenology/, about a minute)
"""
import os
from concurrent.futures import ProcessPoolExecutor

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):  # the search runs in parallel processes
    os.environ.setdefault(_v, "2")

import numpy as np
from scipy.integrate import quad
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, minimize

# Planck 2018 VI, LCDM + running, TT,TE,EE+lowE+lensing, 68% CL (planck2018Running in Running.lean).
NS, SIG_NS = 0.9641, 0.0044
ALPHA, SIG_ALPHA = -0.0045, 0.0067
# The scales of the range benchmark in 1/Mpc, and the pivot.
K_LO, K_PIVOT, K_HI = 0.008, 0.05, 0.1


def growth(z, tau):
    """Cutoff law: power growth factor F(z) of a 4D mode with z = K/K_J."""
    if z >= 1.0:
        return 1.0
    return np.cosh(tau * np.sqrt(1.0 - z * z)) ** 2


def zgrowth(z, tau):
    """Cutoff law: z F'(z), the derivative of F with respect to ln K."""
    if z >= 1.0:
        return 0.0
    s = np.sqrt(1.0 - z * z)
    # F' = 2 cosh sinh * tau * (-z/s) = -tau z sinh(2 tau s)/s; sinh(2 tau s)/s -> 2 tau at s=0.
    ratio = np.sinh(2.0 * tau * s) / s if s > 1e-8 else 2.0 * tau
    return -tau * z * z * ratio


def fluid(z, tau):
    """Fluid law: (F, z F') for an array of z = K/K_J."""
    q = 1.0 - z * z
    s = np.sqrt(np.abs(q))
    grow = q >= 0
    arg = 2.0 * tau * s
    ch = np.where(grow, np.cosh(np.where(grow, arg, 0.0)), np.cos(arg))
    sh = np.where(grow, np.sinh(np.where(grow, arg, 0.0)), np.sin(arg))
    ratio = np.where(s < 1e-7, 2.0 * tau, sh / np.maximum(s, 1e-300))
    return 0.5 * (1.0 + ch), -tau * z * z * ratio


def sound(z, tau):
    """Sound-wave start: (F, z F') for an array of z = K/K_J. F = 1 + sinh^2(tau s)/s^2."""
    q = 1.0 - z * z
    s = np.sqrt(np.abs(q))
    grow = q >= 0
    arg = 2.0 * tau * s
    ch = np.where(grow, np.cosh(np.where(grow, arg, 0.0)), np.cos(arg))
    sh = np.where(grow, np.sinh(np.where(grow, arg, 0.0)), np.sin(arg))
    small = np.abs(q) * tau**2 < 1e-3
    q1, s1 = np.where(small, 1.0, q), np.where(small, 1.0, s)
    x = q * tau**2
    S2 = np.where(small, tau**2 * (1 + x / 3 + 2 * x**2 / 45), (ch - 1.0) / (2.0 * q1))
    dS2 = np.where(small, tau**4 * (1 / 3 + 4 * x / 45 + x**2 / 105),
                   tau * sh / (2.0 * s1 * q1) - (ch - 1.0) / (2.0 * q1**2))
    return 1.0 + S2, -2.0 * z * z * dS2


LAWS = {"fluid": fluid, "sound": sound}


def _grid(n, vmax):
    """Simpson nodes for int dx (1+x^2)^-2 f(sqrt(1+x^2)) with x = sinh v: (cosh v, weights)."""
    v = np.linspace(0.0, vmax, n)
    c = np.cosh(v)
    w = np.ones(n)
    w[1:-1:2], w[2:-1:2] = 4.0, 2.0
    return c, 2.0 * c**-3.0 * w * (v[1] - v[0]) / 3.0


SCAN, MID, FINE, FINER = _grid(1501, 6.0), _grid(12001, 8.0), _grid(60001, 10.0), _grid(240001, 12.0)


def _integrate(f, y):
    """int_{-inf}^{inf} (1 + x^2)^-2 f(y sqrt(1 + x^2)) dx, split at the Jeans cut z = 1."""
    w = lambda x: (1.0 + x * x) ** -2 * f(y * np.sqrt(1.0 + x * x))
    if y >= 1.0:
        return 2.0 * quad(w, 0.0, np.inf, limit=400)[0]
    xc = np.sqrt(1.0 / (y * y) - 1.0)
    inner = quad(w, 0.0, xc, limit=400, epsabs=0.0, epsrel=1e-12)[0]
    outer = quad(w, xc, np.inf, limit=400, epsabs=0.0, epsrel=1e-12)[0]
    return 2.0 * (inner + outer)


def spectrum(y, tau, law="fluid", grid=FINE):
    """(I, dI/d ln y) on the brane."""
    if law in LAWS:
        c, w = grid
        F, D = LAWS[law](y * c, tau)
        return w @ F, w @ D
    return (_integrate(lambda z: growth(z, tau), y), _integrate(lambda z: zgrowth(z, tau), y))


def tilt(y, tau, law="fluid", grid=FINE):
    """n_s - 1 = d ln I / d ln y on the brane."""
    I, J = spectrum(y, tau, law, grid)
    return J / I


def running(y, tau, h=1e-4, law="fluid", grid=FINE):
    """alpha_s = d n_s / d ln y, by a central difference in ln y."""
    return (tilt(y * np.exp(h), tau, law, grid) - tilt(y * np.exp(-h), tau, law, grid)) / (2.0 * h)


def bulk_ratio(y):
    """alpha/(n_s - 1) for the unprojected 4D spectrum with F = exp(2 tau s): 1 + 1/(1 - y^2)."""
    return 1.0 + 1.0 / (1.0 - y * y)


def chi2(ns_minus_1, alpha):
    """A diagnostic, not a likelihood: n_s and alpha_s at the pivot, errors taken as independent."""
    return ((1.0 + ns_minus_1 - NS) / SIG_NS) ** 2 + ((alpha - ALPHA) / SIG_ALPHA) ** 2


def benchmark(k):
    """ln P(k)/P(K_PIVOT) for the central values of LCDM + running. A constructed curve: Planck does
    not measure it directly."""
    L = np.log(k / K_PIVOT)
    return (NS - 1.0) * L + 0.5 * ALPHA * L**2


_L_HI, _L_LO = np.log(K_HI / K_PIVOT), np.log(K_LO / K_PIVOT)
DROP = benchmark(K_HI) - benchmark(K_LO)
# Errors of n_s and alpha_s propagated as independent.
SIG_DROP = np.hypot(SIG_NS * (_L_HI - _L_LO), 0.5 * SIG_ALPHA * (_L_HI**2 - _L_LO**2))


def log_power(y, tau, law="fluid", grid=FINE):
    """ln I at an array of y."""
    if law == "cutoff":
        return np.log([_integrate(lambda z: growth(z, tau), t) for t in y])
    c, w = grid
    return np.log(LAWS[law](np.asarray(y)[:, None] * c, tau)[0] @ w)


def drop(y, tau, law="fluid", grid=FINE):
    """ln P(K_HI)/P(K_LO), with the pivot K_PIVOT at y."""
    L = log_power([y * K_HI / K_PIVOT, y * K_LO / K_PIVOT], tau, law, grid)
    return L[0] - L[1]


def deviation(y, tau, law="fluid", grid=MID, n=400):
    """Largest |ln P - benchmark| at n scales in [K_LO, K_HI], with the best amplitude."""
    k = np.geomspace(K_LO, K_HI, n)
    r = log_power(y * k / K_PIVOT, tau, law, grid) - benchmark(k)
    return 0.5 * (r.max() - r.min())


def residuals(y, tau, law, grid=MID):
    """n_s, alpha_s and the range benchmark, each minus its reference and in units of its error. The
    third is not independent of the first two: the benchmark is made from them."""
    return np.array([(1.0 + tilt(y, tau, law, grid) - NS) / SIG_NS,
                     (running(y, tau, law=law, grid=grid) - ALPHA) / SIG_ALPHA,
                     (drop(y, tau, law, grid) - DROP) / SIG_DROP])


def worst(y, tau, law, grid=MID):
    """The largest of the three |residuals|. No confidence level is attached to it."""
    return np.abs(residuals(y, tau, law, grid)).max()


def objective(y, tau, law, use_range, grid=MID):
    """What the search minimizes: worst, or chi2 of n_s and alpha_s alone."""
    if use_range:
        return worst(y, tau, law, grid)
    return chi2(tilt(y, tau, law, grid), running(y, tau, law=law, grid=grid))


def width(y, tau, law, limit=2.0, reach=1.0):
    """How finely y must be tuned: the distances in ln y, below and above, at fixed tau, to the first
    point where worst reaches limit. inf if that is farther than reach; 0 if worst(y) is above it."""
    f = lambda b: worst(y * np.exp(b), tau, law) - limit
    if f(0.0) >= 0:
        return 0.0, 0.0
    ends = []
    for sign in (-1.0, 1.0):
        a, b = 0.0, min(1e-5, reach)
        while b < reach and f(sign * b) < 0:
            a, b = b, min(1.2 * b, b + 0.01, reach)
        ends.append(brentq(lambda t: f(sign * t), a, b, xtol=1e-7) if f(sign * b) >= 0 else np.inf)
    return tuple(ends)


Y_MIN, PHASE_MAX = 1e-3, 20.0


def scan(law, tau, h=0.02, fine=5e-4):
    """Every local minimum in y of the two objectives at fixed tau: two lists of (value, tau, y).
    ln I is computed at steps h in ln y and interpolated by a cubic spline at steps fine, because some
    minima are much narrower than h."""
    top = np.log(max(1.0, PHASE_MAX / tau))
    u = np.arange(np.log(Y_MIN) + _L_LO - 5 * h, top + _L_HI + 6 * h, h)
    S = CubicSpline(u, np.concatenate([log_power(np.exp(b), tau, law, SCAN)
                                       for b in np.array_split(u, 8)]))
    v = np.arange(np.log(Y_MIN), top, fine)
    n1, al, d = S(v, 1), S(v, 2), S(v + _L_HI) - S(v + _L_LO)
    three = np.abs([(1 + n1 - NS) / SIG_NS, (al - ALPHA) / SIG_ALPHA, (d - DROP) / SIG_DROP]).max(0)
    out = []
    for Y in (chi2(n1, al), three):
        P = np.concatenate([[np.inf], Y, [np.inf]])
        j = np.where((P[1:-1] <= P[:-2]) & (P[1:-1] <= P[2:]))[0]
        out.append([(Y[a], tau, np.exp(v[a])) for a in j])
    return out


def search(args, n_tau=120, n_polish=16):
    """Smallest objective over tau in [0.003, tau_max] and 0.001 <= y <= max(1, 20/tau). Candidates are the
    local minima of the scans, at most 4 per tau, polished with the MID quadrature. A finite search:
    it can miss a minimum narrower than the grid. Returns (value, tau, y)."""
    law, use_range, tau_max = args
    found = []
    for tau in np.geomspace(3e-3, tau_max, n_tau):
        found += sorted(scan(law, tau)[use_range])[:4]

    def f(p):
        tau, y = np.exp(p)
        if not (3e-3 <= tau <= tau_max and Y_MIN <= y <= max(1.0, PHASE_MAX / tau)):
            return 1e9
        return objective(y, tau, law, use_range)

    polished = [minimize(f, np.log([tau, y]), method="Nelder-Mead",
                         options={"initial_simplex": np.log([tau, y]) + np.array([[0, 0], [.02, 0], [0, .002]]),
                                  "xatol": 1e-5, "fatol": 1e-4, "maxfev": 160})
                for _, tau, y in sorted(found)[:n_polish]]
    return min((r.fun, *np.exp(r.x)) for r in polished)


def main():
    print("Unprojected exponential law: alpha/(n_s-1) = 1 + 1/(1-y^2) >= 2 for y in (0, 1).")
    for y in (0.01, 0.3, 0.7):
        print(f"  y={y:5.2f}: ratio {bulk_ratio(y):.4f}")

    print("\nBrane spectrum, fluid law against the cutoff prescription:")
    print(f"  {'tau':>6} {'y':>6} | {'n_s-1':>9} {'alpha_s':>9} {'ln I/I(0)':>10} |"
          f" {'n_s-1':>9} {'alpha_s':>9} {'ln I/I(0)':>10}  (fluid | cutoff)")
    for tau, y in ((0.165, 0.788), (0.188, 0.788), (0.188, 1.0), (0.188, 1.5), (1.0, 0.5), (1.0, 1.0)):
        row = []
        for law in ("fluid", "cutoff"):
            I0 = np.pi / 2 * np.cosh(tau) ** 2
            row += [tilt(y, tau, law), running(y, tau, law=law),
                    np.log(spectrum(y, tau, law)[0] / I0)]
        if y == 1.0:
            row[4] = np.nan  # the cutoff spectrum has no second derivative at the Jeans scale
        print("  {:6.3f} {:6.3f} | {:9.4f} {:9.4f} {:10.4f} | {:9.4f} {:9.4f} {:10.4f}".format(
            tau, y, *row))

    print("\nEnds of the fluid spectrum: I(0) = (pi/2) cosh^2 tau, I(inf) = pi/4, tau = 1:")
    print(f"  I(1e-4)/(pi/2 cosh^2 tau) = {spectrum(1e-4, 1.0)[0] / (np.pi / 2 * np.cosh(1.0)**2):.8f},"
          f"  I(200)/(pi/4) = {spectrum(200.0, 1.0)[0] / (np.pi / 4):.4f}")

    print("\nSearch over tau in [0.003, 30], 0.001 <= y <= max(1, 20/tau), growth alone (no M):")
    print(f"  LCDM + running: n_s = {NS} +- {SIG_NS}, alpha_s = {ALPHA} +- {SIG_ALPHA}; range benchmark "
          f"ln P({K_HI})/P({K_LO}) = {DROP:.3f} +- {SIG_DROP:.3f}")
    print("  worst: largest of the three deviations from Planck's values, in sigma")
    print("  max dev: largest |ln P - benchmark curve| over that range")
    print("  width: distances in ln y, below and above, at fixed tau, over which worst stays below 2")
    cases = [("fluid", False, 30.0), ("fluid", True, 30.0), ("sound", False, 30.0), ("sound", True, 30.0),
             ("sound", True, 0.4)]
    with ProcessPoolExecutor(5) as pool:
        for (law, use_range, tau_max), (_, tau, y) in zip(cases, pool.map(search, cases)):
            n1, a, d = tilt(y, tau, law), running(y, tau, law=law), drop(y, tau, law)
            r, lo_hi = residuals(y, tau, law, FINE), width(y, tau, law)
            err = np.abs(residuals(y, tau, law, FINER) - r).max()
            print(f"  {'rest' if law == 'fluid' else 'sound waves'}, tau <= {tau_max:g}, smallest "
                  f"{'worst' if use_range else 'chi^2 of n_s, alpha_s'}: tau={tau:.5g}, y={y:.6g}\n"
                  f"      n_s={1 + n1:.4f} ({r[0]:+.2f}), alpha_s={a:.4f} ({r[1]:+.2f}), range={d:.3f} "
                  f"({r[2]:+.2f}); chi^2(n_s, alpha_s)={chi2(n1, a):.2f}, worst={np.abs(r).max():.2f}\n"
                  f"      max dev={deviation(y, tau, law):.3f}, width=({lo_hi[0]:.2g}, {lo_hi[1]:.2g}), "
                  f"change of residuals on a finer grid {err:.0e}")

    print("\nCutoff prescription, for comparison: the tuned window it allows")
    tau, y = 0.188, 0.788
    n1, a = tilt(y, tau, "cutoff"), running(y, tau, law="cutoff")
    print(f"  tau={tau}, y={y}: n_s = {1 + n1:.4f}, alpha_s = {a:.4f}, chi^2 = {chi2(n1, a):.2f}")
    n1, a = tilt(y, tau), running(y, tau)
    print(f"  same point, fluid law:    n_s = {1 + n1:.4f}, alpha_s = {a:.4f}, "
          f"chi^2 = {chi2(n1, a):.0f}")


if __name__ == "__main__":
    main()
