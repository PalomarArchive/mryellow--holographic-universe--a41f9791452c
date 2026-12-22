module

public import HolographicUniverse.Jeans
public import HolographicUniverse.Projection
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-!
# P1: linear Jeans growth from rest

The note `phenomenology/p1_jeans/README.md` derives, for a 4D mode with `z = K/K_J`,

  `δ̈ = Γ₀² (1 − z²) δ`.

Started from rest, the power after `τ = Γ₀Δt` is `cosh²(τ√(1 − z²))` for `z ≤ 1` and
`cos²(τ√(z² − 1))` for `z > 1` (`fluidGrowth`). `Jeans.lean` replaces the second by `1`
(`jeansGrowthCutoff`), which is not the evolution from rest. This file uses that evolution.

The spectra here are the growth alone: the thermal factor `M` of Eq. (48) is replaced by a constant.

* `fluidGrowth_spec`: `fluidGrowth τ z` is `δ(τ)²` for the unique solution `δ` with `δ(0) = 1`,
  `δ̇(0) = 0`.
* `differentiableAt_fluidProjected`: the brane spectrum `I(y)`, the projection of Eq. (48), is
  differentiable everywhere. The kink at the Jeans scale was made by the prescription.
* `fluidProjected_zero`, `tendsto_fluidProjected_atTop`: the two ends, `I(0) = (π/2)cosh²τ` and
  `I(y) → π/4` as `y → ∞`, for `τ ≠ 0` (Riemann–Lebesgue).
* `tendsto_integral_spectralIndex_fluid`: **the total tilt over all scales is
  `−ln(2 cosh²τ)`**, for every `τ ≠ 0`.
* `fluidProjected_lt`, `fluid_drop_lt`: for `τ ≠ 0`, at every `k ≥ k_J` the spectrum has already
  fallen by more than `cosh²τ`. So `2 ln cosh τ`, the budget of the cutoff law
  (`tendsto_integral_spectralIndex_jeansBrane`), does not bound the fluid.

**What is not covered.** The tilt and the running at a given `k` are numerical
(`phenomenology/p1_jeans/jeans_tilt.py`). The fluid equation is an input: it is linear, on a static
background, and is not derived from the 5D theory here. So is the start from rest: the P1 note
shows that a start from sound waves changes the tilt. With `M`, which grows without bound at large
`k`, the total tilt over all scales is different.
-/

namespace WhiteHole

open Real Set MeasureTheory Filter Topology

/-! ### The growth law -/

/-- **The linear evolution of the power of a 4D mode**, `z = K/K_J`, started from rest and followed
for `τ = Γ₀Δt`: `cosh²(τ√(1 − z²))` for `z² ≤ 1`, and `cos²(τ√(z² − 1))` for `z² > 1`, where the
mode oscillates. -/
noncomputable def fluidGrowth (τ z : ℝ) : ℝ :=
  if z ^ 2 ≤ 1 then cosh (τ * √(1 - z ^ 2)) ^ 2 else cos (τ * √(z ^ 2 - 1)) ^ 2

/-- The amplitude at time `t`, with `u = z²`. One formula covers both ranges: the square root of a
negative number is `0` in Lean. -/
noncomputable def fluidMode (u t : ℝ) : ℝ := cosh (t * √(1 - u)) * cos (t * √(u - 1))

theorem fluidMode_of_le {u : ℝ} (hu : u ≤ 1) (t : ℝ) : fluidMode u t = cosh (t * √(1 - u)) := by
  simp [fluidMode, sqrt_eq_zero'.2 (by linarith : u - 1 ≤ 0)]

theorem fluidMode_of_ge {u : ℝ} (hu : 1 ≤ u) (t : ℝ) : fluidMode u t = cos (t * √(u - 1)) := by
  simp [fluidMode, sqrt_eq_zero'.2 (by linarith : 1 - u ≤ 0)]

theorem fluidGrowth_eq_mode (τ z : ℝ) : fluidGrowth τ z = fluidMode (z ^ 2) τ ^ 2 := by
  unfold fluidGrowth
  split_ifs with h
  · rw [fluidMode_of_le h]
  · rw [fluidMode_of_ge (not_le.1 h).le]

/-- The amplitude solves the fluid equation, from rest. -/
theorem exists_fluidMode_deriv (u : ℝ) : ∃ δ' : ℝ → ℝ, δ' 0 = 0 ∧
    (∀ t, HasDerivAt (fluidMode u) (δ' t) t) ∧
    ∀ t, HasDerivAt δ' ((1 - u) * fluidMode u t) t := by
  have hl : ∀ (c t : ℝ), HasDerivAt (fun t ↦ t * c) c t := fun c t ↦ by
    simpa using (hasDerivAt_id' t).mul_const c
  rcases le_total u 1 with hu | hu
  · have hf : fluidMode u = fun t ↦ cosh (t * √(1 - u)) := funext (fluidMode_of_le hu)
    have hs : √(1 - u) * √(1 - u) = 1 - u := mul_self_sqrt (by linarith)
    refine ⟨fun t ↦ sinh (t * √(1 - u)) * √(1 - u), by simp, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hf]; exact (hl _ t).cosh
    · have h := (hl (√(1 - u)) t).sinh.mul_const (√(1 - u))
      convert h using 1
      rw [fluidMode_of_le hu, mul_assoc, hs, mul_comm]
  · have hf : fluidMode u = fun t ↦ cos (t * √(u - 1)) := funext (fluidMode_of_ge hu)
    have hs : √(u - 1) * √(u - 1) = u - 1 := mul_self_sqrt (by linarith)
    refine ⟨fun t ↦ -sin (t * √(u - 1)) * √(u - 1), by simp, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hf]; exact (hl _ t).cos
    · have h := (hl (√(u - 1)) t).sin.neg.mul_const (√(u - 1))
      convert h using 1
      rw [fluidMode_of_ge hu, neg_mul, mul_assoc, hs]
      ring

/-- It is the only solution from rest. -/
theorem fluidMode_unique {u : ℝ} {δ δ' : ℝ → ℝ} (h0 : δ 0 = 1) (h0' : δ' 0 = 0)
    (h : ∀ t, HasDerivAt δ (δ' t) t) (h' : ∀ t, HasDerivAt δ' ((1 - u) * δ t) t) :
    δ = fluidMode u := by
  obtain ⟨c', hc0, hc, hc'⟩ := exists_fluidMode_deriv u
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((1 - u) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have key := ODE_solution_unique_univ (v := fun _ p ↦ L p) (s := fun _ ↦ univ) (K := ‖L‖₊)
    (t₀ := 0) (f := fun t ↦ (δ t, δ' t)) (g := fun t ↦ (fluidMode u t, c' t))
    (fun _ ↦ L.lipschitzWith.lipschitzOnWith)
    (fun t ↦ ⟨(HasDerivAt.prodMk (h t) (h' t)).congr_deriv (by simp [L]), mem_univ _⟩)
    (fun t ↦ ⟨(HasDerivAt.prodMk (hc t) (hc' t)).congr_deriv (by simp [L]), mem_univ _⟩)
    (by simp [h0, h0', hc0, fluidMode])
  exact funext fun t ↦ congrArg Prod.fst (congrFun key t)

/-- **The growth factor is the squared solution of the fluid equation from rest.** In units of
`1/Γ₀`, the equation `δ̈ = (1 − z²) δ` with `δ(0) = 1`, `δ̇(0) = 0` has a solution, and for every
solution `fluidGrowth τ z = δ(τ)²`. -/
theorem fluidGrowth_spec (z : ℝ) :
    (∃ δ δ' : ℝ → ℝ, δ 0 = 1 ∧ δ' 0 = 0 ∧ (∀ t, HasDerivAt δ (δ' t) t) ∧
      ∀ t, HasDerivAt δ' ((1 - z ^ 2) * δ t) t) ∧
    ∀ δ δ' : ℝ → ℝ, δ 0 = 1 → δ' 0 = 0 → (∀ t, HasDerivAt δ (δ' t) t) →
      (∀ t, HasDerivAt δ' ((1 - z ^ 2) * δ t) t) → ∀ τ, fluidGrowth τ z = δ τ ^ 2 := by
  refine ⟨?_, fun δ δ' h0 h0' h h' τ ↦ ?_⟩
  · obtain ⟨c', hc0, hc, hc'⟩ := exists_fluidMode_deriv (z ^ 2)
    exact ⟨fluidMode (z ^ 2), c', by simp [fluidMode], hc0, hc, hc'⟩
  · rw [fluidGrowth_eq_mode, fluidMode_unique h0 h0' h h']

/-! ### The derivative in `z` -/

/-- `sinh a / a`, with value `1` at `0`. -/
noncomputable def sinhc (a : ℝ) : ℝ := dslope sinh 0 a

theorem continuous_sinhc : Continuous sinhc := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha
  · exact continuousAt_dslope_same.2 differentiableAt_sinh
  · exact (continuousAt_dslope_of_ne ha).2 continuous_sinh.continuousAt

theorem mul_sinhc (a : ℝ) : a * sinhc a = sinh a := by
  simpa [sinhc] using sub_smul_dslope sinh 0 a

theorem sinhc_zero : sinhc 0 = 1 := by simp [sinhc, dslope_same]

theorem abs_sinhc_le (a : ℝ) : |sinhc a| ≤ cosh a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [sinhc_zero]
  · have h := abs_sinh_le a
    rw [← mul_sinhc, abs_mul] at h
    exact le_of_mul_le_mul_left h (abs_pos.2 ha)

theorem mul_sinc (a : ℝ) : a * sinc a = sin a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [sinc_of_ne_zero ha]; field_simp

/-- The derivative of the power in `u = z²`. -/
noncomputable def fluidSlope (τ u : ℝ) : ℝ :=
  -(τ ^ 2 * (sinhc (2 * τ * √(1 - u)) * sinc (2 * τ * √(u - 1))))

theorem continuous_fluidSlope (τ : ℝ) : Continuous (fluidSlope τ) := by
  unfold fluidSlope
  exact (continuous_const.mul ((continuous_sinhc.comp (by fun_prop)).mul
    (continuous_sinc.comp (by fun_prop)))).neg

theorem hasDerivAt_fluidMode_sq (τ u : ℝ) :
    HasDerivAt (fun u ↦ fluidMode u τ ^ 2) (fluidSlope τ u) u := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 1) (fun v hv ↦ ?_) ?_
    (continuous_fluidSlope τ).continuousAt u
  · rcases hv.lt_or_gt with hv | hv
    · have hs : 0 < √(1 - v) := sqrt_pos.2 (by linarith)
      have h := ((((hasDerivAt_id' v).const_sub 1).sqrt (by linarith)).const_mul τ).cosh.fun_pow 2
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [gt_mem_nhds hv] with w hw
        rw [fluidMode_of_le hw.le]
      · have e : 2 * τ * √(1 - v) * sinhc (2 * τ * √(1 - v)) =
            2 * sinh (τ * √(1 - v)) * cosh (τ * √(1 - v)) := by
          rw [mul_sinhc, mul_assoc, sinh_two_mul]
        simp only [fluidSlope, sqrt_eq_zero'.2 (by linarith : v - 1 ≤ 0), mul_zero, sinc_zero,
          mul_one]
        have e' : τ * sinhc (2 * τ * √(1 - v)) =
            sinh (τ * √(1 - v)) * cosh (τ * √(1 - v)) / √(1 - v) := by
          rw [eq_div_iff hs.ne']; linarith
        push_cast
        linear_combination τ * e'
    · have hs : 0 < √(v - 1) := sqrt_pos.2 (by linarith)
      have h := ((((hasDerivAt_id' v).sub_const 1).sqrt (by linarith)).const_mul τ).cos.fun_pow 2
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds hv] with w hw
        rw [fluidMode_of_ge hw.le]
      · have e : 2 * τ * √(v - 1) * sinc (2 * τ * √(v - 1)) =
            2 * sin (τ * √(v - 1)) * cos (τ * √(v - 1)) := by
          rw [mul_sinc, mul_assoc, sin_two_mul]
        simp only [fluidSlope, sqrt_eq_zero'.2 (by linarith : 1 - v ≤ 0), mul_zero, sinhc_zero,
          one_mul]
        have e' : τ * sinc (2 * τ * √(v - 1)) =
            sin (τ * √(v - 1)) * cos (τ * √(v - 1)) / √(v - 1) := by
          rw [eq_div_iff hs.ne']; linarith
        push_cast
        linear_combination τ * e'
  · unfold fluidMode
    exact Continuous.continuousAt (by fun_prop)

theorem hasDerivAt_fluidGrowth (τ z : ℝ) :
    HasDerivAt (fluidGrowth τ) (fluidSlope τ (z ^ 2) * (2 * z)) z := by
  have h := (hasDerivAt_fluidMode_sq τ (z ^ 2)).comp z (hasDerivAt_pow 2 z)
  have e : fluidGrowth τ = (fun u ↦ fluidMode u τ ^ 2) ∘ fun z ↦ z ^ 2 :=
    funext fun z ↦ fluidGrowth_eq_mode τ z
  rw [e]
  simpa using h

theorem abs_fluidSlope_le (τ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |fluidSlope τ u| ≤ τ ^ 2 * cosh (2 * τ) := by
  rw [fluidSlope, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ)]
  gcongr
  have hs : √(1 - u) ≤ 1 := sqrt_le_one.2 (by linarith)
  have h1 : |sinhc (2 * τ * √(1 - u))| ≤ cosh (2 * τ) := (abs_sinhc_le _).trans (by
    rw [cosh_le_cosh, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) hs)
  calc _ ≤ cosh (2 * τ) * 1 :=
        mul_le_mul h1 (abs_sinc_le_one _) (abs_nonneg _) (cosh_pos _).le
    _ = _ := mul_one _

/-! ### Bounds -/

theorem fluidGrowth_nonneg (τ z : ℝ) : 0 ≤ fluidGrowth τ z := by
  rw [fluidGrowth_eq_mode]; positivity

theorem fluidGrowth_le (τ z : ℝ) : fluidGrowth τ z ≤ cosh τ ^ 2 := by
  unfold fluidGrowth
  split_ifs with h
  · exact jeansGrowthCutoff_le τ z
  · exact (cos_sq_le_one _).trans (one_le_pow₀ (one_le_cosh _))

theorem fluidGrowth_le_one {τ z : ℝ} (hz : 1 ≤ z ^ 2) : fluidGrowth τ z ≤ 1 := by
  rw [fluidGrowth_eq_mode, fluidMode_of_ge hz]
  exact cos_sq_le_one _

theorem abs_fluidGrowth_le (τ z : ℝ) : |fluidGrowth τ z| ≤ cosh τ ^ 2 * (1 + z ^ 2) := by
  rw [abs_of_nonneg (fluidGrowth_nonneg τ z)]
  nlinarith [fluidGrowth_le τ z, mul_nonneg (sq_nonneg (cosh τ)) (sq_nonneg z)]

theorem abs_fluidGrowth_deriv_le (τ z : ℝ) :
    |fluidSlope τ (z ^ 2) * (2 * z)| ≤ 2 * (τ ^ 2 * cosh (2 * τ)) * (1 + |z|) := by
  have h := abs_fluidSlope_le τ (sq_nonneg z)
  have h0 : 0 ≤ τ ^ 2 * cosh (2 * τ) := (abs_nonneg _).trans h
  rw [abs_mul, abs_mul, abs_two]
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg z)]

theorem continuous_fluidGrowth (τ : ℝ) : Continuous (fluidGrowth τ) :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_fluidGrowth τ z).continuousAt

theorem measurable_fluidGrowth_deriv (τ : ℝ) :
    Measurable fun z ↦ fluidSlope τ (z ^ 2) * (2 * z) :=
  (((continuous_fluidSlope τ).comp (continuous_pow 2)).mul (by fun_prop)).measurable

/-! ### The projected spectrum -/

/-- The brane spectrum of the fluid is differentiable everywhere. There is no kink at the Jeans
scale. -/
theorem differentiableAt_fluidProjected (τ y : ℝ) :
    DifferentiableAt ℝ (braneProjection (fluidGrowth τ)) y :=
  (hasDerivAt_braneProjection (hasDerivAt_fluidGrowth τ) (measurable_fluidGrowth_deriv τ)
    (abs_fluidGrowth_le τ) (abs_fluidGrowth_deriv_le τ) y).2.differentiableAt

theorem integrable_fluidProjected (τ y : ℝ) :
    Integrable fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2 * fluidGrowth τ (y * √(1 + x ^ 2)) :=
  integrable_braneProjection (continuous_fluidGrowth τ).measurable (abs_fluidGrowth_le τ) y

theorem continuous_fluidProjected_integrand (τ y : ℝ) :
    Continuous fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2 * fluidGrowth τ (y * √(1 + x ^ 2)) :=
  (continuous_const.div (by fun_prop) (fun x ↦ by positivity)).mul
    ((continuous_fluidGrowth τ).comp (by fun_prop))

/-- **The infrared end.** `I(0) = (π/2) cosh²τ`: the longest modes grow fully. -/
theorem fluidProjected_zero (τ : ℝ) :
    braneProjection (fluidGrowth τ) 0 = π / 2 * cosh τ ^ 2 := by
  have h : fluidGrowth τ 0 = cosh τ ^ 2 := by simp [fluidGrowth]
  simp only [braneProjection, zero_mul, h]
  rw [integral_mul_const, integral_univ_inv_one_add_sq_sq]

/-- In the projection at `y > 0`, every phase `θ ≥ |τ| y` occurs. -/
theorem exists_fluidGrowth_eq_cos {τ y θ : ℝ} (hτ : τ ≠ 0) (hy : 0 < y) (hθ : |τ| * y ≤ θ) :
    ∃ x : ℝ, fluidGrowth τ (y * √(1 + x ^ 2)) = cos θ ^ 2 := by
  have hτ' : 0 < |τ| := abs_pos.2 hτ
  set r := θ / |τ| with hr
  have hyr : y ≤ r := (le_div_iff₀ hτ').2 (by linarith)
  have hr0 : 0 ≤ r := hy.le.trans hyr
  have hx0 : 0 ≤ (r ^ 2 + 1) / y ^ 2 - 1 := by
    rw [sub_nonneg, one_le_div (by positivity)]; nlinarith
  refine ⟨√((r ^ 2 + 1) / y ^ 2 - 1), ?_⟩
  have hz : (y * √(1 + √((r ^ 2 + 1) / y ^ 2 - 1) ^ 2)) ^ 2 = r ^ 2 + 1 := by
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt hx0]
    field_simp
    ring
  rw [fluidGrowth_eq_mode, hz, fluidMode_of_ge (by nlinarith [sq_nonneg r]), add_sub_cancel_right,
    sqrt_sq hr0, ← cos_abs, abs_mul, abs_of_nonneg hr0, hr, mul_div_cancel₀ _ hτ'.ne']

theorem fluidProjected_pos {τ y : ℝ} (hτ : τ ≠ 0) (hy : 0 < y) :
    0 < braneProjection (fluidGrowth τ) y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|τ| * y / π)
  obtain ⟨x, hx⟩ := exists_fluidGrowth_eq_cos (θ := n * π) hτ hy ((div_lt_iff₀ pi_pos).1 hn).le
  refine integral_pos_of_continuous (continuous_fluidProjected_integrand τ y)
    (fun x ↦ mul_nonneg (by positivity) (fluidGrowth_nonneg _ _))
    (integrable_fluidProjected τ y) (x₀ := x) ?_
  have hc : cos (n * π) ^ 2 = 1 := by
    have h := sin_sq_add_cos_sq (n * π)
    rwa [sin_nat_mul_pi, zero_pow two_ne_zero, zero_add] at h
  rw [hx, hc]
  positivity

/-- **At and above the Jeans scale the spectrum is below its value without growth**,
`I(y) < π/2`. With unit weight for the stable modes it would be equal
(`jeansProjected_of_one_le`). -/
theorem fluidProjected_lt {τ y : ℝ} (hτ : τ ≠ 0) (hy : 1 ≤ y) :
    braneProjection (fluidGrowth τ) y < π / 2 := by
  have hy0 : 0 < y := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|τ| * y / π)
  have hn' := ((div_lt_iff₀ pi_pos).1 hn).le
  obtain ⟨x, hx⟩ := exists_fluidGrowth_eq_cos (θ := n * π + π / 2) hτ hy0 (by linarith [pi_pos])
  have hc : cos (n * π + π / 2) = 0 := by
    rw [cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  have hle : ∀ x : ℝ, fluidGrowth τ (y * √(1 + x ^ 2)) ≤ 1 := fun x ↦
    fluidGrowth_le_one (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hy (one_le_sqrt_one_add_sq x)))
  have h := integral_pos_of_continuous
    (f := fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2 - 1 / (1 + x ^ 2) ^ 2 * fluidGrowth τ (y * √(1 + x ^ 2)))
    ((continuous_const.div (by fun_prop) (fun x ↦ by positivity)).sub
      (continuous_fluidProjected_integrand τ y))
    (fun x ↦ sub_nonneg.2 (mul_le_of_le_one_right (by positivity) (hle x)))
    (integrable_inv_one_add_sq_sq.sub (integrable_fluidProjected τ y)) (x₀ := x)
    (by rw [hx, hc, zero_pow two_ne_zero, mul_zero, sub_zero]; positivity)
  rw [integral_sub integrable_inv_one_add_sq_sq (integrable_fluidProjected τ y),
    integral_univ_inv_one_add_sq_sq] at h
  exact sub_pos.1 h

/-- **`2 ln cosh τ` is not a bound for the fluid.** For `τ ≠ 0`, at every `y ≥ 1` the spectrum has
already fallen by more than `cosh²τ`, the whole drop that unit weight allows. -/
theorem fluid_drop_lt {τ y : ℝ} (hτ : τ ≠ 0) (hy : 1 ≤ y) :
    log (braneProjection (fluidGrowth τ) y) - log (braneProjection (fluidGrowth τ) 0) <
      -2 * log (cosh τ) := by
  have hc : cosh τ ≠ 0 := (cosh_pos τ).ne'
  have h := log_lt_log (fluidProjected_pos hτ (by linarith)) (fluidProjected_lt hτ hy)
  rw [fluidProjected_zero, log_mul (by positivity) (by positivity), log_pow]
  push_cast
  linarith

/-! ### The ultraviolet end -/

/-- The projection weight, with `u = √(1 + x²)` as the variable. -/
theorem integral_fourier_weight (ω : ℝ) :
    ∫ v : ℝ, (Real.fourierChar (-(v * ω)) : Circle) •
        (Ioi (1 : ℝ)).indicator (fun v ↦ (((v ^ 3 * √(v ^ 2 - 1))⁻¹ : ℝ) : ℂ)) v =
      ∫ x in Ioi (0 : ℝ), (Real.fourierChar (-(√(1 + x ^ 2) * ω)) : Circle) •
        ((1 / (1 + x ^ 2) ^ 2 : ℝ) : ℂ) := by
  have himg : (fun x : ℝ ↦ √(1 + x ^ 2)) '' Ioi 0 = Ioi 1 := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (lt_sqrt zero_le_one).2 (by nlinarith [sq_pos_of_pos (mem_Ioi.1 hx)])
    · intro hv
      have hv' : 1 < v := hv
      refine ⟨√(v ^ 2 - 1), sqrt_pos.2 (by nlinarith), ?_⟩
      dsimp only
      rw [sq_sqrt (by nlinarith), add_sub_cancel, sqrt_sq (by linarith)]
  have hinj : InjOn (fun x : ℝ ↦ √(1 + x ^ 2)) (Ioi 0) := fun a ha b hb h ↦ by
    have h' := (sqrt_inj (by positivity) (by positivity)).1 h
    exact (sq_eq_sq₀ (mem_Ioi.1 ha).le (mem_Ioi.1 hb).le).1 (by linarith)
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ √(1 + x ^ 2)) (x / √(1 + x ^ 2)) (Ioi 0) x := fun x _ ↦ by
    have h := (((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity : 1 + x ^ 2 ≠ 0))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    norm_num
    field_simp
  have h1 : (fun v : ℝ ↦ (Real.fourierChar (-(v * ω)) : Circle) •
      (Ioi (1 : ℝ)).indicator (fun v ↦ (((v ^ 3 * √(v ^ 2 - 1))⁻¹ : ℝ) : ℂ)) v) =
      (Ioi (1 : ℝ)).indicator fun v ↦ (Real.fourierChar (-(v * ω)) : Circle) •
        (((v ^ 3 * √(v ^ 2 - 1))⁻¹ : ℝ) : ℂ) := by
    ext v
    by_cases hv : v ∈ Ioi (1 : ℝ) <;> simp [hv]
  rw [h1, integral_indicator measurableSet_Ioi, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx' : 0 < x := hx
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < √(1 + x ^ 2) := sqrt_pos.2 hu
  have hs2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt hu.le
  have e : x / √(1 + x ^ 2) * (√(1 + x ^ 2) ^ 3 * √(√(1 + x ^ 2) ^ 2 - 1))⁻¹ =
      1 / (1 + x ^ 2) ^ 2 := by
    rw [hs2, add_sub_cancel_left, sqrt_sq hx'.le]
    nth_rewrite 3 [← hs2]
    field_simp
  rw [abs_of_pos (by positivity), smul_comm, ← e, Complex.real_smul, ← Complex.ofReal_mul]

/-- **Riemann–Lebesgue for the projection.** `∫ (1 + x²)⁻² cos(a√(1 + x²)) dx → 0`. -/
theorem tendsto_integral_cos_weight :
    Tendsto (fun a : ℝ ↦ ∫ x : ℝ, 1 / (1 + x ^ 2) ^ 2 * cos (a * √(1 + x ^ 2))) atTop (𝓝 0) := by
  have hRL := (Real.tendsto_integral_exp_smul_cocompact
    ((Ioi (1 : ℝ)).indicator fun v ↦ (((v ^ 3 * √(v ^ 2 - 1))⁻¹ : ℝ) : ℂ))).mono_left
      atTop_le_cocompact
  simp_rw [integral_fourier_weight] at hRL
  have hdiv : Tendsto (fun a : ℝ ↦ a / (2 * π)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have h2 := ((Complex.continuous_re.tendsto 0).comp (hRL.comp hdiv)).const_mul 2
  simp only [Complex.zero_re, mul_zero] at h2
  refine h2.congr fun a ↦ ?_
  have hint : IntegrableOn (fun x : ℝ ↦
      (Real.fourierChar (-(√(1 + x ^ 2) * (a / (2 * π)))) : Circle) •
        ((1 / (1 + x ^ 2) ^ 2 : ℝ) : ℂ)) (Ioi 0) := by
    refine (integrable_inv_one_add_sq_sq.integrableOn (s := Ioi 0)).mono' ?_ ?_
    · refine (Continuous.aestronglyMeasurable ?_)
      exact (Real.continuous_fourierChar.comp (by fun_prop)).smul (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun x ↦ by positivity)))
    · refine Eventually.of_forall fun x ↦ ?_
      rw [Circle.norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hre : (∫ x in Ioi (0 : ℝ), (Real.fourierChar (-(√(1 + x ^ 2) * (a / (2 * π)))) : Circle) •
        ((1 / (1 + x ^ 2) ^ 2 : ℝ) : ℂ)).re =
      ∫ x in Ioi (0 : ℝ), 1 / (1 + x ^ 2) ^ 2 * cos (a * √(1 + x ^ 2)) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have e : 2 * π * -(√(1 + x ^ 2) * (a / (2 * π))) = -(a * √(1 + x ^ 2)) := by
      field_simp
    simp only [Complex.reCLM_apply, Circle.smul_def, Real.fourierChar_apply, e, smul_eq_mul,
      Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, cos_neg]
    ring
  simp only [Function.comp]
  rw [hre, ← integral_comp_abs (f := fun x ↦ 1 / (1 + x ^ 2) ^ 2 * cos (a * √(1 + x ^ 2)))]
  simp only [sq_abs]

/-- **The ultraviolet end.** For `τ ≠ 0`, `I(y) → π/4` as `y → ∞`: the power of a mode that
oscillates averages to half its value at rest. -/
theorem tendsto_fluidProjected_atTop {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (braneProjection (fluidGrowth τ)) atTop (𝓝 (π / 4)) := by
  have hτ' : 0 < |τ| := abs_pos.2 hτ
  have hcos := tendsto_integral_cos_weight.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * |τ|))
  have hsmall : Tendsto (fun y : ℝ ↦ |τ| * π / 2 * y⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (|τ| * π / 2)
  have hmain : Tendsto (fun y : ℝ ↦ π / 4 + 1 / 2 *
      ∫ x : ℝ, 1 / (1 + x ^ 2) ^ 2 * cos (2 * |τ| * y * √(1 + x ^ 2))) atTop (𝓝 (π / 4)) := by
    have h := (hcos.const_mul (1 / 2)).const_add (π / 4)
    rw [mul_zero, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_dist hmain (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ hsmall)
  filter_upwards [eventually_ge_atTop 1] with y hy
  have hy0 : 0 < y := by linarith
  have hic : Integrable fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2 * cos (2 * |τ| * y * √(1 + x ^ 2)) := by
    refine integrable_inv_one_add_sq_sq.mono' (Continuous.aestronglyMeasurable
      ((continuous_const.div (by fun_prop) (fun x ↦ by positivity)).mul (by fun_prop))) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have e : π / 4 + 1 / 2 * ∫ x : ℝ, 1 / (1 + x ^ 2) ^ 2 * cos (2 * |τ| * y * √(1 + x ^ 2)) =
      ∫ x : ℝ, 1 / 2 * (1 / (1 + x ^ 2) ^ 2 +
        1 / (1 + x ^ 2) ^ 2 * cos (2 * |τ| * y * √(1 + x ^ 2))) := by
    rw [integral_const_mul, integral_add integrable_inv_one_add_sq_sq hic,
      integral_univ_inv_one_add_sq_sq]
    ring
  have hsum : Integrable fun x : ℝ ↦ 1 / 2 * (1 / (1 + x ^ 2) ^ 2 +
      1 / (1 + x ^ 2) ^ 2 * cos (2 * |τ| * y * √(1 + x ^ 2))) :=
    (integrable_inv_one_add_sq_sq.add hic).const_mul _
  rw [Real.dist_eq, e, braneProjection, ← integral_sub hsum (integrable_fluidProjected τ y),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq_sq.const_mul (|τ| * y⁻¹))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · have hs := one_le_sqrt_one_add_sq x
    set s := √(1 + x ^ 2) with hsdef
    have hz : 1 ≤ y * s := one_le_mul_of_one_le_of_one_le hy hs
    have hz2 : 1 ≤ (y * s) ^ 2 := one_le_pow₀ hz
    set r := √((y * s) ^ 2 - 1) with hrdef
    have hr0 : 0 ≤ r := sqrt_nonneg _
    have hr2 : r ^ 2 = (y * s) ^ 2 - 1 := sq_sqrt (by linarith)
    have hrz : r ≤ y * s := by nlinarith
    have hdiff : y * s - r ≤ y⁻¹ := by
      rw [le_inv_comm₀ (by
        by_contra hc
        have : y * s = r := le_antisymm (by linarith) hrz
        rw [← this] at hr2; linarith) hy0, inv_eq_one_div, le_div_iff₀ (by
        by_contra hc
        have : y * s = r := le_antisymm (by linarith) hrz
        rw [← this] at hr2; linarith)]
      nlinarith
    have hF : fluidGrowth τ (y * s) = 1 / 2 * (1 + cos (2 * |τ| * r)) := by
      rw [fluidGrowth_eq_mode, fluidMode_of_ge hz2, ← hrdef, ← cos_abs, abs_mul, abs_of_nonneg hr0,
        cos_sq, mul_assoc]
      ring
    have hcd : |cos (2 * |τ| * y * s) - cos (2 * |τ| * r)| ≤ 2 * |τ| * y⁻¹ := by
      refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [show 2 * |τ| * y * s - 2 * |τ| * r = 2 * |τ| * (y * s - r) by ring,
        abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      gcongr
    have hw : 0 < 1 / (1 + x ^ 2) ^ 2 := by positivity
    rw [hF, show 1 / 2 * (1 / (1 + x ^ 2) ^ 2 + 1 / (1 + x ^ 2) ^ 2 * cos (2 * |τ| * y * s)) -
        1 / (1 + x ^ 2) ^ 2 * (1 / 2 * (1 + cos (2 * |τ| * r))) =
      1 / (1 + x ^ 2) ^ 2 * (1 / 2 * (cos (2 * |τ| * y * s) - cos (2 * |τ| * r))) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos hw, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    calc _ ≤ 1 / (1 + x ^ 2) ^ 2 * (1 / 2 * (2 * |τ| * y⁻¹)) := by gcongr
      _ = _ := by ring
  · rw [integral_const_mul, integral_univ_inv_one_add_sq_sq]; ring

/-! ### The total tilt -/

/-- **The total tilt of the fluid's brane spectrum.** For `C · I(k/k_J)` with `τ ≠ 0`, the total
tilt over all scales, `∫₀^∞ (n_s − 1) d ln k`, is exactly `−ln(2 cosh²τ)`, as an improper integral
at both ends. The growth of the unstable modes gives `cosh²τ`. The factor `2` is the average
of `cos²` over the phases in the projection. `M` is not included. -/
theorem tendsto_integral_spectralIndex_fluid {C τ kJ : ℝ} (hC : C ≠ 0) (hτ : τ ≠ 0)
    (hkJ : 0 < kJ) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ k in p.1..p.2,
        (spectralIndex (fun k ↦ C * braneProjection (fluidGrowth τ) (k / kJ)) k - 1) / k)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-log (2 * cosh τ ^ 2))) := by
  set I := braneProjection (fluidGrowth τ)
  set K := 2 * (τ ^ 2 * cosh (2 * τ))
  have hK0 : 0 ≤ K := by positivity
  have hc : 0 < cosh τ := cosh_pos τ
  have hdI : ∀ y, HasDerivAt (fun k ↦ I (k / kJ)) (deriv I (y / kJ) * (1 / kJ)) y := fun y ↦ by
    have h : HasDerivAt I (deriv I (y / kJ)) ((fun k ↦ k / kJ) y) :=
      (differentiableAt_fluidProjected τ (y / kJ)).hasDerivAt
    exact h.comp y ((hasDerivAt_id' y).div_const kJ)
  have hKb : ∀ y, |deriv (fun k ↦ I (k / kJ)) y| ≤ K * π / kJ * (1 + 1 / kJ) * (1 + |y|) :=
    fun y ↦ by
      have h := abs_deriv_braneProjection_le (hasDerivAt_fluidGrowth τ)
        (measurable_fluidGrowth_deriv τ) (abs_fluidGrowth_le τ) (abs_fluidGrowth_deriv_le τ)
        (y / kJ)
      rw [(hdI y).deriv, abs_mul, abs_of_pos (by positivity : 0 < 1 / kJ)]
      have h1 : 1 + |y / kJ| ≤ (1 + 1 / kJ) * (1 + |y|) := by
        rw [abs_div, abs_of_pos hkJ]
        have : 0 ≤ 1 / kJ := by positivity
        have e : |y| / kJ = 1 / kJ * |y| := by ring
        nlinarith [abs_nonneg y]
      calc |deriv I (y / kJ)| * (1 / kJ) ≤ K * ((1 + 1 / kJ) * (1 + |y|)) * π * (1 / kJ) := by
            gcongr
            exact h.trans (by gcongr)
        _ = _ := by ring
  have hns : ∀ k, spectralIndex (fun k ↦ C * I (k / kJ)) k = spectralIndex (fun k ↦ I (k / kJ)) k :=
    fun k ↦ by
      rw [spectralIndex, spectralIndex, ((hdI k).const_mul C).deriv, (hdI k).deriv, mul_left_comm,
        mul_div_mul_left _ _ hC]
  simp_rw [hns]
  have h0 : Tendsto (fun a ↦ log (I (a / kJ))) (𝓝[>] 0) (𝓝 (log (π / 2 * cosh τ ^ 2))) := by
    have h1 : ContinuousAt (fun a ↦ I (a / kJ)) 0 := (hdI 0).continuousAt
    have h2 : I (0 / kJ) = π / 2 * cosh τ ^ 2 := by rw [zero_div]; exact fluidProjected_zero τ
    have h3 := (h1.log (by rw [h2]; positivity)).tendsto
    rw [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun b ↦ log (I (b / kJ))) atTop (𝓝 (log (π / 4))) :=
    ((tendsto_fluidProjected_atTop hτ).comp (tendsto_id.atTop_div_const hkJ)).log (by positivity)
  have hlim := (h1.comp tendsto_snd).sub (h0.comp (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := atTop)))
  have hval : log (π / 4) - log (π / 2 * cosh τ ^ 2) = -log (2 * cosh τ ^ 2) := by
    rw [← log_div (by positivity) (by positivity), ← log_inv]
    congr 1
    field_simp
    norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ 0 < p.2 :=
    (eventually_mem_nhdsWithin.prod_mk (eventually_gt_atTop 0))
  filter_upwards [he] with p hp
  exact (integral_spectralIndex_div hp.1 hp.2 (fun y ↦ (hdI y).differentiableAt)
    (fun y hy ↦ fluidProjected_pos hτ (div_pos hy hkJ)) hKb).symm

end WhiteHole
