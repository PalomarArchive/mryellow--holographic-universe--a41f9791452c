module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-!
# Holographic Universe: advertised statements

This module is the statement surface that a reader audits. It imports only Mathlib. It restates
the definitions the statements use; `comparator.json` checks that each one is identical to its
counterpart in the `HolographicUniverse` library. `Solution.lean` proves the theorems.

The setting is R. Pourhasan, N. Afshordi and R. B. Mann, *Out of the White Hole: A Holographic
Origin for the Big Bang*, arXiv:1309.1487, JCAP 04 (2014) 005. In that paper, a thermal atmosphere
fills the 5D black-hole bulk just outside a 3-brane. The power spectrum of curvature perturbations
on the brane is set by the thermal integral `M(κ)` of its Eq. (44), projected onto the brane by Eq.
(48).

**What the paper claims about the tilt.** The paper evaluates `M` at `κ = 0`, which gives a
scale-invariant spectrum. It does not claim that this simple model gives the observed red tilt,
`n_s ≈ 0.965 < 1`. It says that the deviation from scale invariance "is not predicted in our simple
model", offers possible origins as speculation, and leaves the mechanism to future work. The model
is a starting point that needs an extension. The results below make that precise: they fix what the
simple model gives at every scale, and two exact properties of linear Jeans growth.

1. **The constants.** `ζ(5)` as a real series, its identification with `riemannZeta 5`, and
   rigorous bounds; the Bose–Einstein integral `∫₀^∞ x⁵eˣ/(eˣ − 1)² dx = 120 ζ(5)`; and
   `M(0) = 15 ζ(5)/π² ≈ 1.576`, the value the paper states, with certified bounds.
2. **The simple model is blue.** The thermal part of `M`, without the vacuum term `ω₊ω₋/4`, is
   strictly increasing in `|κ|`. Its second derivative at `0` along a ray is
   `(10ζ(5) − ζ(3))/(16π²) > 0`, so the coefficient of `κ²` is half of that. The spectral index is
   `n_s(k) > 1` at every scale `k > 0`, both for the 4D spectrum along a ray, `C · M(k/s)`, and for
   the brane spectrum of Eq. (48), `C · ∫ (1 + x²)⁻² M(k√(1 + x²)/s) dx`. So the red tilt has to
   come from an extension, as the paper expects.
3. **The Jeans extension.** The paper suggests a residual Jeans instability as one possible origin
   of the tilt. Two growth laws are used here, and they are different.
   (a) *Unprojected, exponential.* For `C · exp(2τ√(1 − (k/k_J)²))` with `0 < k < k_J`, the running
   of the spectral index is an exact multiple of its tilt.
   (b) *Projected, growth from rest.* A mode with `z = K/K_J` obeys `δ̈ = (1 − z²) δ`. From rest,
   its power is multiplied by `cosh²(τ√(1 − z²))` for `z ≤ 1` and `cos²(τ√(z² − 1))` for `z > 1`.
   This factor alone, projected onto the brane as in Eq. (48) with the thermal factor `M` replaced
   by a constant, has total tilt `∫₀^∞ (n_s − 1) d ln k = −ln(2 cosh²τ)` for every `τ ≠ 0`. The
   identity does not hold for the full spectrum, because `M` grows without bound at large `k`.

The spectral index is `n_s(k) = 1 + d ln|P|/d ln k` and its running is `α_s = d n_s/d ln k`,
written with `deriv` so that no differentiability is assumed in the definitions. A power spectrum
has amplitude `C > 0`; the theorems need only `C ≠ 0`. The fluid equation and the start from rest
are inputs: they are not derived from the 5D theory in Lean.
-/

open Real MeasureTheory Filter Topology

namespace WhiteHole

/-! ## Definitions -/

/-- `ζ(5) = ∑_{n ≥ 1} 1/n⁵` as a real number. -/
noncomputable def zeta5 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5

/-- `ζ(3) = Σ_{n ≥ 1} 1/n³`, as a real series. -/
noncomputable def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

/-- The Bose–Einstein occupation number `n(x) = 1/(eˣ - 1)`. -/
noncomputable def bose (x : ℝ) : ℝ := 1 / (exp x - 1)

/-- Momentum space `ℝ⁴` of the thermal integral. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `ω_± = √(κ'² + κ²/4 ± κ·κ')`, with `sgn = ±1`. -/
noncomputable def omegaPM (sgn : ℝ) (κ κ' : E4) : ℝ :=
  √(‖κ'‖ ^ 2 + ‖κ‖ ^ 2 / 4 + sgn * inner ℝ κ κ')

/-- **The thermal part of `M(κ)`, Eq. (44) of the paper.** The integrand is
`ω₊ω₋ (n₊n₋ + (n₊ + n₋)/2)/(2π)⁴`: the product `ω₊ω₋ [1/2 + n₊][1/2 + n₋]` without its vacuum term
`ω₊ω₋/4`. -/
noncomputable def thermalM (κ : E4) : ℝ :=
  ∫ κ' : E4, omegaPM 1 κ κ' * omegaPM (-1) κ κ'
    * (bose (omegaPM 1 κ κ') * bose (omegaPM (-1) κ κ')
      + (bose (omegaPM 1 κ κ') + bose (omegaPM (-1) κ κ')) / 2) / (2 * π) ^ 4

/-- The unit vector `e = (1, 0, 0, 0)`. -/
noncomputable def eR : E4 := EuclideanSpace.single 0 1

/-- `M` along the ray, `m(t) = M(t e)`. -/
noncomputable def mRay (t : ℝ) : ℝ := thermalM (t • eR)

/-- The scalar spectral index `n_s(k) = 1 + d ln|P| / d ln k = 1 + k P'(k)/P(k)`, for
`k > 0`, `P` differentiable at `k` and `P(k) ≠ 0`. -/
noncomputable def spectralIndex (P : ℝ → ℝ) (k : ℝ) : ℝ := 1 + k * deriv P k / P k

/-- The running of the spectral index, `α_s(k) = d n_s / d ln k = k · n_s′(k)`. -/
noncomputable def runningIndex (P : ℝ → ℝ) (k : ℝ) : ℝ := k * deriv (spectralIndex P) k

/-- **The projection of Eq. (48).** `∫ (1 + x²)⁻² F(y√(1 + x²)) dx`, the integral over the fourth
momentum component `k₄ = kx` of a 4D spectrum `F`. For `F = 1` it is `π/2`. -/
noncomputable def braneProjection (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, 1 / (1 + x ^ 2) ^ 2 * F (y * √(1 + x ^ 2))

/-- **The linear evolution of the power of a 4D mode**, `z = K/K_J`, started from rest and followed
for `τ = Γ₀Δt`: `cosh²(τ√(1 − z²))` for `z² ≤ 1`, and `cos²(τ√(z² − 1))` for `z² > 1`, where the
mode oscillates. -/
noncomputable def fluidGrowth (τ z : ℝ) : ℝ :=
  if z ^ 2 ≤ 1 then cosh (τ * √(1 - z ^ 2)) ^ 2 else cos (τ * √(z ^ 2 - 1)) ^ 2

end WhiteHole

namespace HolographicUniverse

open WhiteHole

/-! ## 1. The constants -/

/-- **`ζ(5)`.** The real series `zeta5` is Mathlib's Riemann zeta function at `5`, and
`1.0369 ≤ ζ(5) ≤ 1.0370`. -/
theorem zeta5_spec : riemannZeta 5 = (zeta5 : ℂ) ∧ 1.0369 ≤ zeta5 ∧ zeta5 ≤ 1.0370 := by
  sorry

/-- **The Bose–Einstein integral.** `∫₀^∞ x⁵ eˣ/(eˣ - 1)² dx = 120 ζ(5)`. -/
theorem integral_bose :
    ∫ y in Set.Ioi (0 : ℝ), y ^ 5 * (exp y / (exp y - 1) ^ 2) = 120 * zeta5 := by
  sorry

/-- **`M(0) = 15 ζ(5)/π²`**, the value the paper states (`≈ 1.576`), with certified bounds. -/
theorem thermalM_zero : thermalM 0 = 15 * zeta5 / π ^ 2 ∧
    1.5758 ≤ thermalM 0 ∧ thermalM 0 ≤ 1.5761 := by
  sorry

/-! ## 2. The simple model is blue -/

/-- **`M` is strictly increasing in `|κ|`.** -/
theorem thermalM_lt_of_norm_lt {κ₁ κ₂ : E4} (h : ‖κ₁‖ < ‖κ₂‖) : thermalM κ₁ < thermalM κ₂ := by
  sorry

/-- **The second derivative at zero.** Along a ray, `m′(0) = 0` and
`m″(0) = (10ζ(5) − ζ(3))/(16π²)`, which is positive. The coefficient of `κ²` in the Taylor expansion
is half of it, `(10ζ(5) − ζ(3))/(32π²)`. -/
theorem mRay_second_order : deriv mRay 0 = 0 ∧
    HasDerivAt (deriv mRay) ((10 * zeta5 - zeta3) / (16 * π ^ 2)) 0 ∧
    0 < (10 * zeta5 - zeta3) / (16 * π ^ 2) := by
  sorry

/-- **The 4D thermal spectrum is blue at every scale.** For `P(k) = C·M(k/s)` with `C ≠ 0` and
`s > 0`, `n_s(k) > 1` at every `k > 0`. Since `M(κ)` depends only on `|κ|`, `m` is `M` along any
ray. This is the spectrum before the projection of Eq. (48). -/
theorem spectralIndex_thermal_gt_one {C s k : ℝ} (hC : C ≠ 0) (hs : 0 < s) (hk : 0 < k) :
    1 < spectralIndex (fun k ↦ C * mRay (k / s)) k := by
  sorry

/-- **The brane spectrum of Eq. (48) is blue at every scale.** For
`P(k) = C · ∫ (1 + x²)⁻² M(k√(1 + x²)/s) dx` with `C ≠ 0` and `s = a_b T_b > 0`, `n_s(k) > 1` at
every `k > 0`. `M` is the thermal part, without the vacuum term. -/
theorem spectralIndex_thermalProjected_gt_one {C s k : ℝ} (hC : C ≠ 0) (hs : 0 < s) (hk : 0 < k) :
    1 < spectralIndex (fun k ↦ C * braneProjection mRay (k / s)) k := by
  sorry

/-! ## 3. The Jeans extension -/

/-- **The Jeans running, unprojected exponential law.** For the spectrum
`P(k) = C · e^{2τ√(1 − (k/k_J)²)}`, below the Jeans scale and with `y = k/k_J`, the tilt is
`n_s − 1 = −2τy²/√(1 − y²)` and the running is exactly `α_s = (1 + 1/(1 − y²))(n_s − 1)`. -/
theorem jeans_tilt_and_running {C τ kJ k : ℝ} (hC : C ≠ 0) (hkJ : 0 < kJ) (hk : 0 < k)
    (hk' : k < kJ) :
    spectralIndex (fun k ↦ C * exp (2 * τ * √(1 - (k / kJ) ^ 2))) k - 1 =
        -(2 * τ * (k / kJ) ^ 2 / √(1 - (k / kJ) ^ 2)) ∧
      runningIndex (fun k ↦ C * exp (2 * τ * √(1 - (k / kJ) ^ 2))) k =
        (1 + 1 / (1 - (k / kJ) ^ 2)) *
          (spectralIndex (fun k ↦ C * exp (2 * τ * √(1 - (k / kJ) ^ 2))) k - 1) := by
  sorry

/-- **The growth factor is the squared solution of the fluid equation from rest.** In units of
`1/Γ₀`, the equation `δ̈ = (1 − z²) δ` with `δ(0) = 1`, `δ̇(0) = 0` has a solution, and for every
solution `fluidGrowth τ z = δ(τ)²`. -/
theorem fluidGrowth_spec (z : ℝ) :
    (∃ δ δ' : ℝ → ℝ, δ 0 = 1 ∧ δ' 0 = 0 ∧ (∀ t, HasDerivAt δ (δ' t) t) ∧
      ∀ t, HasDerivAt δ' ((1 - z ^ 2) * δ t) t) ∧
    ∀ δ δ' : ℝ → ℝ, δ 0 = 1 → δ' 0 = 0 → (∀ t, HasDerivAt δ (δ' t) t) →
      (∀ t, HasDerivAt δ' ((1 - z ^ 2) * δ t) t) → ∀ τ, fluidGrowth τ z = δ τ ^ 2 := by
  sorry

/-- **The total tilt of projected Jeans growth from rest.** For the growth-only brane spectrum
`P(k) = C · ∫ (1 + x²)⁻² F(k√(1 + x²)/k_J) dx` with `F = fluidGrowth τ`, `C ≠ 0`, `τ ≠ 0` and
`k_J > 0`, the total tilt over all scales, `∫₀^∞ (n_s − 1) d ln k`, is exactly `−ln(2 cosh²τ)`, as
an improper integral at both ends. The unstable modes give `cosh²τ`; the factor `2` is the average
of `cos²` over the phases in the projection. The thermal factor `M` is not included. -/
theorem fluid_total_tilt {C τ kJ : ℝ} (hC : C ≠ 0) (hτ : τ ≠ 0) (hkJ : 0 < kJ) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ k in p.1..p.2,
        (spectralIndex (fun k ↦ C * braneProjection (fluidGrowth τ) (k / kJ)) k - 1) / k)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-log (2 * cosh τ ^ 2))) := by
  sorry

end HolographicUniverse
