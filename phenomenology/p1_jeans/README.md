# P1: red tilt from a residual Jeans instability

Pathway P1 of [`docs/TESTABILITY.md`](../../docs/TESTABILITY.md). Sec. 5 of the paper suggests
that the gravitational Jeans instability of the bulk thermal atmosphere, active for less than a
Hubble time, could give the observed red tilt. This note works that out at linear order and
confronts it with Planck 2018. Run the numbers with

```bash
cd phenomenology && uv run python p1_jeans/jeans_tilt.py
```

**Result.** P1 is **open**. The answer depends on how the modes start, which the paper does not
specify:

- **From rest**, no point in a numerical search fits. The best one has `χ² ≈ 36` for `n_s` and `α_s`,
  because the running is too large. The growth-only spectrum of this case is formalized in Lean.
- **From sound waves**, a start with the velocities of a gas without self-gravity, the search finds
  points near `τ ≈ 0.25` and `k ≈ 5.3k_J` where `n_s`, `α_s` and a benchmark for the change of power between
  `0.008` and `0.1 Mpc⁻¹` are each within 2σ of the values from Planck's fit. This compares three summary
  numbers with the growth alone. It is not a fit to the data.

The paper offers this instability as a possible origin of the tilt and defers the calculation to
future work, so this is a test of a suggestion, not of a claim.

**Corrections (2026-12-22).** Earlier versions of this note called P1 ruled out. First they gave the
modes above the Jeans scale a constant weight `F = 1`, which is not the evolution from rest. Then they
used the solution from rest, but did not say that the verdict depends on that start. Section 5 has the
comparison.

## 1. The atmosphere

The paper's atmosphere is a thermal gas of one massless scalar in 4+1 flat dimensions:

- `ρ = ∫ d⁴k/(2π)⁴ ω n(ω) = (2π²/(2π)⁴)·Γ(5)ζ(5)T⁵ = 3ζ(5)T⁵/π²` (the integral of `M7.1`),
- `p = ρ/4` (radiation in 4 space dimensions), so `c_s² = 1/4` and `ρ + p = 5ρ/4`.

## 2. Linear growth

The paper writes the 5D metric with `g₀₀ = -(1 + 4Φ₄)` (longitudinal gauge, Sec. 4). The Newtonian
potential is `2Φ₄`, and in 5D its source is `8πG_b(2ρ + 4p)/3` (for dust this is the paper's `∇²Φ₄ =
(8πG_b/3)ρ`). For a relativistic fluid on a static background (the Jeans swindle):

- continuity: `∂_t δρ = -(ρ + p)∇·v`,
- Euler: `(ρ + p)∂_t v = -∇δp - (ρ + p)∇(2Φ₄)`,
- Poisson: `∇²(2Φ₄) = 8πG_b(2δρ + 4δp)/3`.

With `δp = δρ/4` these give, for a 4D wavenumber `K`,

  `δ̈ = (Γ₀² - c_s²K²) δ`,  `Γ₀² = 10πG_b ρ`,  `K_J² = Γ₀²/c_s² = 40πG_b ρ`.

With `M₅³ = 1/(32πG_b)` (Eq. 2, `IsM5`), `K_J² = (15ζ(5)/4π²)·T⁵/M₅³`, so

  `K_J ≈ 0.63 T (T/M₅)^{3/2} ≈ 0.044 T` at `T/M₅ = 0.17`.

The paper quotes `0.2 T (T/M₅)^{3/2}`. The factor of 3 does not matter for the results on the
growth alone, which are in terms of `y = k/k_J` and `τ`. It does matter for the size of the thermal
correction in Section 3, which depends on `κ_J`. `T/M₅ = 0.17` is the value from Eq. (49) for the simple
model.

Modes with `K < K_J` grow, and those with `K > K_J` oscillate. Let `τ = Γ₀Δt` be the duration in units
of the growth time of the longest modes, `z = K/K_J` and `s = √(1 - z²)`. The two solutions are
`C = cosh(τs)`, which starts from rest, and `S = sinh(τs)/s`, which starts with velocity only. For
`z > 1` they are `cos(τ√(z² - 1))` and `sin(τ√(z² - 1))/√(z² - 1)`. If the density and the velocity are
uncorrelated at the start, the power in a mode is multiplied by `F = C² + R(z)S²`, where `R` is the
ratio of the velocity power to the density power, in units of `Γ₀²`. Two starts are used here:

- **From rest**, `R = 0`: `F = cosh²(τ√(1 - z²))` for `z ≤ 1`, and `cos²(τ√(z² - 1))` for `z > 1`. Lean
  proves that this is the square of the only solution with `δ = 1` and `δ̇ = 0` at the start
  (`fluidGrowth_spec`).
- **From sound waves**, `R = z²`: `F = 1 + S²`, which is `1 + τ²` at `z = 1`. This is an assumed
  ensemble. In a fluid without self-gravity, sound waves in equilibrium have `P_δ̇ = c_s²K²P_δ`, with `δ`
  and `δ̇` uncorrelated (`δ̇` is the rate of change of the density, not the fluid velocity). Gravity then
  acts for a time `Δt`. Modes far above the Jeans scale keep their power, `F → 1`. The paper does not
  derive this state, and its atmosphere is a gas of free particles, not a fluid.

The longest modes grow in amplitude by `cosh τ` in both cases. Sec. 5 argues that `Γ₀Δt` is limited by
the Hubble time, so `τ` is the residual growth.

## 3. Projection onto the brane

Eq. (48) gets the brane spectrum from the 4D one by integrating over the fourth momentum
component `k₄ = kx`, so `K = k√(1 + x²)`. With the growth included,

  `Δ²_ζ(k) ∝ I(y) = ∫ dx (1 + x²)⁻² F(y√(1 + x²))`,  `y = k/k_J`,

with `k_J` the comoving Jeans wavenumber at `a_b`. Without growth, `I = π/2`
(`integral_univ_inv_one_add_sq_sq`). Then `n_s - 1 = d ln I/d ln y` and `α_s = dn_s/d ln y`.

**The thermal factor is left out.** The full spectrum has `M(κ_J y√(1 + x²))·F` under the integral.
Here `M` is replaced by its value at `0`, so `I` is the spectrum of the growth alone. `M` adds a
blue tilt of its own (`spectralIndex_thermalProjected_gt_one`). On the brane this is about `0.074κ²`
for small `κ`, twice the value along a ray. With `κ_J ≈ 0.044` that is about `1.4×10⁻⁴` at the Jeans
scale, and negligible there. At `k = 5.3k_J` it is about `0.004`, and at `12k_J` about `0.02`.
Planck's error on `n_s` is `0.0044`, so a real fit has to include it, and would move to other values
of `τ` and `y`. At very large `k`, `M` grows linearly, so statements about all scales (results 2 and
3 below) hold for the growth alone and not for the full spectrum.

## 4. Results

**Exact statements.**

1. *Unprojected shape, exponential law.* For `F = e^{2τ√(1-y²)}`, the large-growth form,
   `α_s/(n_s - 1) = 1 + 1/(1 - y²) ≥ 2`. A red tilt always comes with a running at least twice its
   size, with the same sign.
2. *The two ends, from rest.* `I(0) = (π/2)cosh²τ`: the longest modes grow fully. For `τ ≠ 0`,
   `I(y) → π/4` as `y → ∞`: the phases of the short modes average out in the projection, and `cos²`
   averages to `1/2`.
3. *The total tilt of the growth, from rest.* So `∫₀^∞ (n_s - 1) d ln k = -ln(2 cosh²τ)`, for every
   `τ ≠ 0`.
4. *The Jeans scale is not an edge, from rest.* `I` is differentiable everywhere. At every `y ≥ 1`, for
   `τ ≠ 0`, it is already below `π/2`, so the spectrum has fallen by more than `cosh²τ`.
5. *From sound waves.* `I(0) = (π/2)cosh²τ` and `I(y) → π/2`, so the total tilt is `-2 ln cosh τ`. This
   follows from `F = 1 + S²` by dominated convergence. It is not formalized.

Results 1 to 4 are proved in Lean (Section 7).

**Numerics** (`jeans_tilt.py`). The data are Planck 2018 VI, ΛCDM + running,
TT,TE,EE+lowE+lensing: `n_s = 0.9641 ± 0.0044` and `α_s = -0.0045 ± 0.0067`. The curve with these central
values has `ln P(0.1)/P(0.008) = -0.084 ± 0.015` (`k` in Mpc⁻¹). This range benchmark is constructed from
the fit, with the errors propagated as independent. Planck does not measure it separately. The script
scans `0.003 ≤ τ ≤ 30` and `0.001 ≤ y ≤ max(1, 20/τ)`, keeps up to four local minima for each `τ`, and
refines the best 16. It minimizes either `χ²` of `n_s` and `α_s`, or the largest of the three deviations.
The deviations are in units of the error, in brackets:

| Start | Minimized | `τ`, `y` | `n_s` | `α_s` | `ln P(0.1)/P(0.008)` | Shape | Width in `ln y` |
|---|---|---|---|---|---|---|---|
| Rest | `χ²` (36.0) | 30, 0.012 | 0.985 (+4.7) | −0.030 (−3.7) | −0.030 (+3.7) | 0.028 | – |
| Rest | largest | 30, 0.012 | 0.983 (+4.3) | −0.033 (−4.3) | −0.033 (+3.5) | 0.027 | – |
| Sound waves | `χ²` (0.0) | 1.0, 11.3 | 0.964 (0.0) | −0.005 (0.0) | −0.250 (−11) | 0.112 | – |
| Sound waves | largest | 1.48, 12.0 | 0.961 (−0.6) | −0.009 (−0.6) | −0.075 (+0.6) | 0.028 | −0.0002, +0.0004 |
| Sound waves, `τ ≤ 0.4` | largest | 0.248, 5.32 | 0.956 (−1.8) | −0.016 (−1.8) | −0.058 (+1.8) | 0.013 | −0.013, +0.16 |

"Shape" is the largest `|ln P - benchmark curve|` over 400 scales between `0.008` and `0.1 Mpc⁻¹`,
with the best amplitude. "Width" is how far `ln y` can move down and up, at fixed `τ`, before one of
the three deviations reaches 2σ. "–" means that the point itself is outside. From sound waves, more
than one point has `χ² ≈ 0` at the pivot (another is `τ ≈ 0.22`, `y ≈ 6.4`).

**Which match matters.** The closest match from sound waves is finely tuned: a change of `0.04%` in
`k/k_J` spoils it. The match at `τ ≈ 0.25` is not as close, but `k/k_J` can change from `-1%` to
`+17%`, and the spectrum stays closer to the benchmark curve over the whole range.

From rest, the best points are at small `y`. There `F` is analytic in `K²`, so `α_s → 2(n_s - 1)`, and on
that line `χ²` is at least 37. The best value found, 36.0, is close to this limit.

From sound waves, the points in the table have `y > 1`, so every mode that enters at the pivot is stable.
The tilt there does not come from unstable growth. Gravity weakens the restoring force of the sound
waves, which raises their density power by `S² = sin²(τ√(z² - 1))/(z² - 1)`, more at small `z`. This also
makes the spectrum oscillate, so three numbers at and around the pivot do not fix its shape.

**What the numbers do not show.** The search is finite. It can miss a minimum narrower than its grid,
and it does not cover `y > max(1, 20/τ)`. The three numbers are summary values. The range
benchmark is made from `n_s` and `α_s`, so it is not independent of them, and no confidence level belongs
to the three together. A verdict needs
the full spectrum, with `M`, in a CMB likelihood. The amplitude also changes with the growth, so
`T_b/M₅` from Eq. (49), and with it `κ_J`, would have to be fitted again.

## 5. Verdict for G1

**Open.** From rest, P1 does not pass: no fit was found. From sound waves, each of the three summary
numbers can be within 2σ, for the growth alone. Whether it fits the data is not known. Which start
applies depends on how the atmosphere forms, and that needs the consistent treatment of backreaction
that the paper defers.

`jeans_tilt.py` keeps the earlier prescription, `F = 1` above the Jeans scale (`law="cutoff"`), for
comparison:

| `τ`, `y` | Quantity | Cutoff `F = 1` | From rest, `cos²` |
|---|---|---|---|
| 0.188, 0.788 | `n_s - 1` | −0.037 | −0.077 |
| 0.188, 0.788 | `α_s` | −0.003 | −0.147 |
| 0.188, 1 | `ln I(y)/I(0)` | −0.035 | −0.063 |
| 0.188, 1.5 | `ln I(y)/I(0)` | −0.035 | −0.137 |

The first two rows are a point that fits Planck at the pivot under the cutoff (`χ² ≈ 0.1`). From
rest, it has `χ² ≈ 540`. Unit weight for `z > 1` is not wrong in itself: it is what the initial
ratio `R = z² - 1` gives. But with `R = 0` for `z ≤ 1`, we know of no physical reason for that
choice. The cutoff has the same two ends as the sound-wave start, but not the same spectrum in
between.

## 6. Assumptions

What the results depend on, in order of importance:

1. **Initial conditions.** Section 5: they decide the outcome. Both starts give an `F` that is analytic
   in `K²`, so `α_s → 2(n_s - 1)` as `y → 0` holds for both.
2. **Linear theory.** At `τ ≈ 0.2` the growth is mild, so this is safe there. In the `y ≪ 1` regime `τ` is
   large, and nonlinear growth would follow.
3. **Static background.** The paper assumes static equilibrium at `a_b`. In an expanding bulk
   region the growth is a power law in time, but `Γ(K)` stays analytic in `K²`.
4. **No damping.** The stable modes oscillate for ever. Damping would replace `cos²` by something
   smaller at large `z`.
5. **One scalar degree of freedom**, as in the paper. More species change `K_J` only.
6. **Projection by Eq. (48).** As in the paper, the `Z₂` boundary condition is used for the observable,
   but its effect on the thermal correlator within a thermal wavelength of the brane is neglected.

## 7. Lean (M8, `Jeans.lean` and `JeansFluid.lean`)

Result 1 is proved for the spectrum `C·e^{2τ√(1 - (k/k_J)²)}`, before the projection:

- `spectralIndex_jeans`: below `k_J`, `n_s - 1 = -2τy²/√(1 - y²)`.
- `runningIndex_jeans`: `α_s = (1 + 1/(1 - y²))(n_s - 1)`, exactly. `runningIndex_jeans_le`:
  `α_s ≤ 2(n_s - 1)` for `τ ≥ 0`.
- `spectralIndex_jeans_above`: above `k_J`, `n_s = 1`, because this law has no growth there.
- `planck2018Running_not_fits_jeans`: no such spectrum fits Planck 2018 with running, for any
  `C ≠ 0`, `τ ≥ 0` and `k_J ≠ k_*`.

`Running.lean` (TESTABILITY P4) proves the leading-order form of result 1 for any sum of power-law
tilts with its sign condition.

Results 2 to 4 are proved for the law from rest, `fluidGrowth`, projected by `braneProjection`, without
the thermal factor:

- `fluidGrowth_spec`: the law is `δ(τ)²` for the unique solution of `δ̈ = (1 - z²)δ` from rest.
- `fluidProjected_zero`, `tendsto_fluidProjected_atTop`: the two ends. The second uses the
  Riemann–Lebesgue lemma.
- `tendsto_integral_spectralIndex_fluid`: the total tilt is `-ln(2 cosh²τ)`, for `τ ≠ 0`.
- `differentiableAt_fluidProjected`, `fluidProjected_lt`, `fluid_drop_lt`: result 4.

The projected tilt and running at a given `k`, and everything about the sound-wave start, are not
formalized.

`Jeans.lean` also keeps the theorems about the cutoff law (`jeansGrowthCutoff`, `jeansProjected`):
for that prescription, `n_s` is exactly 1 whenever `k > k_J` (`spectralIndex_jeansProjected_above`),
and the total tilt is `-2 ln cosh τ` (`tendsto_integral_spectralIndex_jeansBrane`). They are correct
theorems about a law that is not the evolution from rest.
