module

public import HolographicUniverse.Cascade
public import HolographicUniverse.Integrals

@[expose] public section

/-!
# The projection onto the brane, Eq. (48)

Eq. (48) of the paper gets the brane spectrum from a 4D one by an integral over the fourth
momentum component `k₄ = kx`:

  `Δ²(k) ∝ ∫ dx (1 + x²)⁻² F(y √(1 + x²))`,  `y = k/s`.

This file defines it for any `F` (`braneProjection`). With `F = M` along a ray (`mRay`) and
`s = a_b T_b` it is the thermal spectrum of Eq. (48) in full, at every `k`, with the vacuum term of
`M` omitted, as in the paper.

* `hasDerivAt_braneProjection`: the derivative passes under the integral, if `F′` grows at most
  linearly.
* `spectralIndex_thermalProjected_gt_one`: **the projected thermal spectrum is blue at every
  scale.** For `P(k) = C · braneProjection M (k/s)`, `n_s(k) > 1` at every `k > 0`. So the simple
  model of Sec. 4 does not produce the observed red tilt. The paper says so itself: it calls the
  deviation from scale invariance "not predicted" and leaves its origin to an extension.
* `ObsData.not_fits_thermalProjected`: so it fits no release with `n_s < 1`.
* `ObsData.not_fits_thermal_mul_projected`: the same for the thermal spectrum times a
  nondecreasing factor `0 ≤ G ≤ 1`, applied before the projection.
  `ObsData.not_fits_cascade_projected` is the case of linear cascading gravity.
* `integral_spectralIndex_div`: `∫_a^b (n_s − 1) d ln k = ln P(b) − ln P(a)`.
-/

namespace WhiteHole

open Real Set MeasureTheory Filter Topology

/-- **The projection of Eq. (48).** `∫ (1 + x²)⁻² F(y√(1 + x²)) dx`, the integral over the fourth
momentum component `k₄ = kx` of a 4D spectrum `F`. For `F = 1` it is `π/2`. -/
noncomputable def braneProjection (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, 1 / (1 + x ^ 2) ^ 2 * F (y * √(1 + x ^ 2))

theorem one_le_sqrt_one_add_sq (x : ℝ) : 1 ≤ √(1 + x ^ 2) :=
  (le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg x])

/-- `F` of at most quadratic growth has a projection. -/
theorem integrable_braneProjection {F : ℝ → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ z, |F z| ≤ B * (1 + z ^ 2)) (y : ℝ) :
    Integrable fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2 * F (y * √(1 + x ^ 2)) := by
  have hB0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB 0)
  refine (integrable_inv_one_add_sq.const_mul (B * (1 + y ^ 2))).mono' ?_ ?_
  · exact ((by fun_prop : Measurable fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2).mul
      (hF.comp (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    have hu : 0 < 1 + x ^ 2 := by positivity
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hB _) (by positivity)).trans ?_
    rw [mul_pow, sq_sqrt hu.le]
    have h : 1 + y ^ 2 * (1 + x ^ 2) ≤ (1 + y ^ 2) * (1 + x ^ 2) := by nlinarith [sq_nonneg x]
    calc 1 / (1 + x ^ 2) ^ 2 * (B * (1 + y ^ 2 * (1 + x ^ 2)))
        ≤ 1 / (1 + x ^ 2) ^ 2 * (B * ((1 + y ^ 2) * (1 + x ^ 2))) := by gcongr
      _ = B * (1 + y ^ 2) * (1 + x ^ 2)⁻¹ := by field_simp

theorem abs_projection_deriv_le {g : ℝ → ℝ} {K : ℝ} (hK : ∀ z, |g z| ≤ K * (1 + |z|)) (y x : ℝ) :
    |1 / (1 + x ^ 2) ^ 2 * (g (y * √(1 + x ^ 2)) * √(1 + x ^ 2))| ≤
      K * (1 + |y|) * (1 + x ^ 2)⁻¹ := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hs := one_le_sqrt_one_add_sq x
  set s := √(1 + x ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 + x ^ 2 := sq_sqrt hu.le
  have hs0 : 0 < s := by linarith
  rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos (by positivity)]
  have h1 : |g (y * s)| ≤ K * (1 + |y| * s) := by
    simpa [abs_mul, abs_of_pos hs0] using hK (y * s)
  have h2 : 1 + |y| * s ≤ (1 + |y|) * s := by nlinarith [abs_nonneg y]
  calc 1 / (1 + x ^ 2) ^ 2 * (|g (y * s)| * s)
      ≤ 1 / (1 + x ^ 2) ^ 2 * (K * ((1 + |y|) * s) * s) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = K * (1 + |y|) * (s ^ 2 / (1 + x ^ 2) ^ 2) := by ring
    _ = K * (1 + |y|) * (1 + x ^ 2)⁻¹ := by rw [hs2]; field_simp

/-- **Differentiation under the projection**, for `F′ = g` of at most linear growth. -/
theorem hasDerivAt_braneProjection {F g : ℝ → ℝ} (hd : ∀ z, HasDerivAt F (g z) z)
    (hg : Measurable g) {B K : ℝ} (hB : ∀ z, |F z| ≤ B * (1 + z ^ 2))
    (hK : ∀ z, |g z| ≤ K * (1 + |z|)) (y₀ : ℝ) :
    Integrable (fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2 * (g (y₀ * √(1 + x ^ 2)) * √(1 + x ^ 2))) ∧
    HasDerivAt (braneProjection F)
      (∫ x : ℝ, 1 / (1 + x ^ 2) ^ 2 * (g (y₀ * √(1 + x ^ 2)) * √(1 + x ^ 2))) y₀ := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have hF : Measurable F :=
    (continuous_iff_continuousAt.2 fun z ↦ (hd z).continuousAt).measurable
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := Metric.ball y₀ 1)
    (F := fun y x ↦ 1 / (1 + x ^ 2) ^ 2 * F (y * √(1 + x ^ 2)))
    (F' := fun y x ↦ 1 / (1 + x ^ 2) ^ 2 * (g (y * √(1 + x ^ 2)) * √(1 + x ^ 2)))
    (bound := fun x ↦ K * (1 + (|y₀| + 1)) * (1 + x ^ 2)⁻¹) (Metric.ball_mem_nhds y₀ one_pos)
    (Eventually.of_forall fun y ↦ (integrable_braneProjection hF hB y).aestronglyMeasurable)
    (integrable_braneProjection hF hB y₀) ?_ ?_ (integrable_inv_one_add_sq.const_mul _) ?_
  · exact ((by fun_prop : Measurable fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2).mul
      ((hg.comp (by fun_prop)).mul (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun x y hy ↦ ?_
    have hy' : |y| ≤ |y₀| + 1 := by
      have := mem_ball_iff_norm.1 hy
      rw [Real.norm_eq_abs] at this
      linarith [abs_sub_abs_le_abs_sub y y₀]
    rw [Real.norm_eq_abs]
    refine (abs_projection_deriv_le hK y x).trans ?_
    gcongr
  · refine Eventually.of_forall fun x y _ ↦ ?_
    have h := ((hd (y * √(1 + x ^ 2))).comp y
      ((hasDerivAt_id' y).mul_const (√(1 + x ^ 2)))).const_mul (1 / (1 + x ^ 2) ^ 2)
    simpa only [one_mul, Function.comp_def] using h

/-- The derivative of the projection grows at most linearly. -/
theorem abs_deriv_braneProjection_le {F g : ℝ → ℝ} (hd : ∀ z, HasDerivAt F (g z) z)
    (hg : Measurable g) {B K : ℝ} (hB : ∀ z, |F z| ≤ B * (1 + z ^ 2))
    (hK : ∀ z, |g z| ≤ K * (1 + |z|)) (y : ℝ) :
    |deriv (braneProjection F) y| ≤ K * (1 + |y|) * π := by
  rw [(hasDerivAt_braneProjection hd hg hB hK y).2.deriv, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (K * (1 + |y|)))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]; exact abs_projection_deriv_le hK y x
  · rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- A continuous, nonnegative, integrable function that is nonzero somewhere has a positive
integral. -/
theorem integral_pos_of_continuous {f : ℝ → ℝ} (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (hi : Integrable f) {x₀ : ℝ} (hx : f x₀ ≠ 0) : 0 < ∫ x, f x := by
  rw [integral_pos_iff_support_of_nonneg h0 hi]
  exact hc.isOpen_support.measure_pos volume ⟨x₀, hx⟩

/-! ### The integrated tilt -/

/-- **The integrated tilt** of a positive differentiable spectrum:
`∫_a^b (n_s − 1) d ln k = ln P(b) − ln P(a)`. -/
theorem integral_spectralIndex_div {P : ℝ → ℝ} {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ y, DifferentiableAt ℝ P y) (hpos : ∀ y, 0 < y → 0 < P y)
    (hK : ∀ y, |deriv P y| ≤ K * (1 + |y|)) :
    ∫ y in a..b, (spectralIndex P y - 1) / y = log (P b) - log (P a) := by
  have h0 : ∀ y ∈ uIcc a b, 0 < y := fun y hy ↦ by
    rcases mem_uIcc.1 hy with h | h <;> linarith [h.1]
  have hcont : Continuous P := continuous_iff_continuousAt.2 fun y ↦ (hd y).continuousAt
  have hcongr : EqOn (fun y ↦ (spectralIndex P y - 1) / y) (fun y ↦ deriv P y * (P y)⁻¹)
      (uIcc a b) := fun y hy ↦ by
    have hy0 := (h0 y hy).ne'
    have := (hpos y (h0 y hy)).ne'
    simp only [spectralIndex]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hdi : IntervalIntegrable (deriv P) volume a b :=
    (by fun_prop : Continuous fun y : ℝ ↦ K * (1 + |y|)).intervalIntegrable a b |>.mono_fun'
      (measurable_deriv P).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hK y))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ log (P y))
    (fun y hy ↦ ?_) (hdi.mul_continuousOn
      (hcont.continuousOn.inv₀ fun y hy ↦ (hpos y (h0 y hy)).ne'))
  simpa only [div_eq_mul_inv] using (hd y).hasDerivAt.log (hpos y (h0 y hy)).ne'

/-! ### The projected thermal spectrum -/

/-- `m′` is bounded. -/
theorem exists_abs_deriv_mRay_le : ∃ K, ∀ t, |deriv mRay t| ≤ K := by
  refine ⟨(∫ w : E4, 3 / 2 * phiR w) / (2 * π) ^ 4, fun t ↦ ?_⟩
  have hp : (0 : ℝ) < (2 * π) ^ 4 := by positivity
  rw [deriv_mRay, abs_div, abs_of_pos hp]
  gcongr
  rw [b1_add_a1, ← Real.norm_eq_abs,
    ← integral_sub_right_eq_self (fun w ↦ 3 / 2 * phiR w) (t • eR)]
  refine norm_integral_le_of_norm_le ((integrable_phiR.comp_sub_right (t • eR)).const_mul _)
    (Eventually.of_forall fun w ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (phiR_nonneg _)]
  exact mul_le_mul_of_nonneg_right (abs_gR_le w) (phiR_nonneg _)

/-- `m` grows at most linearly, so its projection converges. -/
theorem exists_mRay_bounds : ∃ B K, (∀ t, |mRay t| ≤ B * (1 + t ^ 2)) ∧
    ∀ t, |deriv mRay t| ≤ K * (1 + |t|) := by
  obtain ⟨K, hK⟩ := exists_abs_deriv_mRay_le
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ⟨|mRay 0| + K, K, fun t ↦ ?_, fun t ↦ (hK t).trans ?_⟩
  · have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := mRay) (C := K)
      (fun x _ ↦ (hasDerivAt_mRay x).differentiableAt) (fun x _ ↦ hK x) (mem_univ 0) (mem_univ t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
    have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
    have h2 := abs_sub_abs_le_abs_sub (mRay t) (mRay 0)
    nlinarith [abs_nonneg (mRay 0), sq_nonneg t, mul_le_mul_of_nonneg_left h1 hK0,
      mul_nonneg (abs_nonneg (mRay 0)) (sq_nonneg t)]
  · nlinarith [abs_nonneg t]

theorem continuous_mRay : Continuous mRay :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_mRay t).continuousAt

theorem hasDerivAt_thermalProjected (y : ℝ) :
    Integrable (fun x : ℝ ↦
      1 / (1 + x ^ 2) ^ 2 * (deriv mRay (y * √(1 + x ^ 2)) * √(1 + x ^ 2))) ∧
    HasDerivAt (braneProjection mRay)
      (∫ x : ℝ, 1 / (1 + x ^ 2) ^ 2 * (deriv mRay (y * √(1 + x ^ 2)) * √(1 + x ^ 2))) y := by
  obtain ⟨B, K, hB, hK⟩ := exists_mRay_bounds
  exact hasDerivAt_braneProjection
    (fun z ↦ (hasDerivAt_mRay z).differentiableAt.hasDerivAt) (measurable_deriv _) hB hK y

/-- An everywhere positive integrable function has a positive integral. -/
theorem integral_pos_of_pos {f : ℝ → ℝ} (h : ∀ x, 0 < f x) (hi : Integrable f) :
    0 < ∫ x, f x := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (h x).le) hi,
    show Function.support f = univ from eq_univ_of_forall fun x ↦ (h x).ne']
  simp

theorem thermalProjected_pos {y : ℝ} (hy : 0 ≤ y) : 0 < braneProjection mRay y := by
  obtain ⟨B, K, hB, -⟩ := exists_mRay_bounds
  exact integral_pos_of_pos (fun x ↦ mul_pos (by positivity) (mRay_pos (by positivity)))
    (integrable_braneProjection continuous_mRay.measurable hB y)

theorem deriv_thermalProjected_pos {y : ℝ} (hy : 0 < y) :
    0 < deriv (braneProjection mRay) y := by
  obtain ⟨hi, hd⟩ := hasDerivAt_thermalProjected y
  rw [hd.deriv]
  exact integral_pos_of_pos (fun x ↦ mul_pos (by positivity)
    (mul_pos (deriv_mRay_pos (by positivity)) (by positivity))) hi

/-- **The projected thermal spectrum is blue at every scale.** For the spectrum of Eq. (48),
`P(k) = C · ∫ (1 + x²)⁻² M(k√(1 + x²)/s) dx` with `C ≠ 0` and `s = a_b T_b > 0`, `n_s(k) > 1` at
every `k > 0`. `M` is the thermal part of Eq. (44), without the vacuum term. -/
theorem spectralIndex_thermalProjected_gt_one {C s k : ℝ} (hC : C ≠ 0) (hs : 0 < s) (hk : 0 < k) :
    1 < spectralIndex (fun k ↦ C * braneProjection mRay (k / s)) k := by
  have hκ : 0 < k / s := div_pos hk hs
  have h2 := thermalProjected_pos hκ.le
  rw [spectralIndex_comp hC hs.ne' (hasDerivAt_thermalProjected _).2.differentiableAt h2.ne']
  have h1 := deriv_thermalProjected_pos hκ
  have : 0 < k / s * deriv (braneProjection mRay) (k / s) / braneProjection mRay (k / s) := by
    positivity
  linarith

/-- **The third falsification theorem on the brane.** The thermal spectrum of Eq. (48) fits no
release with `n_s < 1`, for any amplitude and any `a_b T_b`. -/
theorem ObsData.not_fits_thermalProjected (d : ObsData) (hns : d.ns_hi < 1) {C s : ℝ}
    (hC : C ≠ 0) (hs : 0 < s) : ¬ d.Fits (fun k ↦ C * braneProjection mRay (k / s)) := by
  rintro ⟨-, -, h⟩
  linarith [spectralIndex_thermalProjected_gt_one hC hs d.kPivot_pos]

/-! ### Nondecreasing factors, before the projection -/

/-- The projection of a nondecreasing function is nondecreasing. -/
theorem monotoneOn_braneProjection {F : ℝ → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ z, |F z| ≤ B * (1 + z ^ 2)) (hm : MonotoneOn F (Ioi 0)) :
    MonotoneOn (braneProjection F) (Ioi 0) := fun a ha b hb hab ↦ by
  refine integral_mono (integrable_braneProjection hF hB a) (integrable_braneProjection hF hB b)
    fun x ↦ ?_
  have hs : 0 < √(1 + x ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_left (hm (mul_pos ha hs) (mul_pos hb hs)
    (mul_le_mul_of_nonneg_right hab hs.le)) (by positivity)

/-- The projection at `y > 0` sees `F` on `(0, ∞)` only. -/
theorem braneProjection_congr {F G : ℝ → ℝ} (h : ∀ z, 0 < z → F z = G z) {y : ℝ} (hy : 0 < y) :
    braneProjection F y = braneProjection G y := by
  unfold braneProjection
  congr 1
  ext x
  rw [h _ (by positivity)]

/-- **The fourth falsification theorem on the brane.** Multiply the 4D thermal spectrum by a
measurable factor `G` with values in `[0, 1]` that is nondecreasing on `(0, ∞)`, then project as in
Eq. (48). The result fits no release with `n_s < 1`. Here `q = K/s` and `r = s/s′`, so the factor
is `G(K/s′)`. -/
theorem ObsData.not_fits_thermal_mul_projected (d : ObsData) (hns : d.ns_hi < 1) {C s r : ℝ}
    {G : ℝ → ℝ} (hC : 0 < C) (hs : 0 < s) (hr : 0 < r) (hGm : Measurable G)
    (hG : MonotoneOn G (Ioi 0)) (hG0 : ∀ q, 0 < q → 0 ≤ G q) (hG1 : ∀ q, 0 < q → G q ≤ 1) :
    ¬ d.Fits (fun k ↦ C * braneProjection (fun q ↦ mRay q * G (r * q)) (k / s)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨B, K, hB, -⟩ := exists_mRay_bounds
  set H : ℝ → ℝ := fun q ↦ mRay q * G (r * q) with hH
  set F : ℝ → ℝ := (Ioi (0 : ℝ)).indicator H with hFdef
  have hFm : Measurable F :=
    (continuous_mRay.measurable.mul (hGm.comp (measurable_const_mul r))).indicator measurableSet_Ioi
  have hFH : ∀ q, 0 < q → H q = F q := fun q hq ↦ (indicator_of_mem (mem_Ioi.2 hq) H).symm
  have hF0 : ∀ q, 0 ≤ F q := fun q ↦ indicator_nonneg (fun q (hq : 0 < q) ↦
    mul_nonneg (mRay_pos hq.le).le (hG0 _ (mul_pos hr hq))) q
  have hFB : ∀ z, |F z| ≤ B * (1 + z ^ 2) := fun z ↦ by
    refine le_trans ?_ (hB z)
    by_cases hz : 0 < z
    · rw [← hFH z hz, hH, abs_mul, abs_of_nonneg (hG0 _ (mul_pos hr hz))]
      exact mul_le_of_le_one_right (abs_nonneg _) (hG1 _ (mul_pos hr hz))
    · rw [hFdef, indicator_of_notMem (by simpa using hz), abs_zero]
      exact abs_nonneg _
  have hmono : MonotoneOn F (Ioi 0) := fun a ha b hb hab ↦ by
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    rw [← hFH a ha', ← hFH b hb']
    exact mul_le_mul (strictMonoOn_mRay.monotoneOn ha'.le hb'.le hab)
      (hG (mul_pos hr ha') (mul_pos hr hb') (by gcongr)) (hG0 _ (mul_pos hr ha'))
      (mRay_pos hb'.le).le
  have hP : MonotoneOn (fun k ↦ C * braneProjection H (k / s)) (Ioi 0) := fun a ha b hb hab ↦ by
    have hab' := monotoneOn_braneProjection hFm hFB hmono (div_pos ha hs) (div_pos hb hs)
      (div_le_div_of_nonneg_right hab hs.le)
    rw [← braneProjection_congr hFH (div_pos ha hs), ← braneProjection_congr hFH (div_pos hb hs)]
      at hab'
    exact mul_le_mul_of_nonneg_left hab' hC.le
  have hP0 : 0 ≤ C * braneProjection H (d.kPivot / s) := by
    rw [braneProjection_congr hFH (div_pos d.kPivot_pos hs)]
    exact mul_nonneg hC.le (integral_nonneg fun x ↦ mul_nonneg (by positivity) (hF0 _))
  have hd := deriv_nonneg_of_monotoneOn d.kPivot_pos hP
  have := div_nonneg (mul_nonneg d.kPivot_pos.le hd) hP0
  rw [spectralIndex] at h
  linarith

/-- **Linear cascading gravity, on the brane.** `ObsData.not_fits_cascade` with the cascade factor
applied to the 4D spectrum and then projected as in Eq. (48). The screening profile `σ` is
nonnegative, measurable, and decreases with `K`. -/
theorem ObsData.not_fits_cascade_projected (d : ObsData) (hns : d.ns_hi < 1) {C s r m L : ℝ}
    {σ : ℝ → ℝ} (hC : 0 < C) (hs : 0 < s) (hr : 0 < r) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hσ : AntitoneOn σ (Ioi 0)) (hσm : Measurable σ) (hσ0 : ∀ K, 0 < K → 0 ≤ σ K) :
    ¬ d.Fits (fun k ↦ C * braneProjection (fun q ↦ mRay q * cascadeG m L σ (r * q)) (k / s)) :=
  d.not_fits_thermal_mul_projected hns hC hs hr
    (by unfold cascadeG cascadeFactor; fun_prop) (cascadeG_monotoneOn hm hL hσ)
    (fun K hK ↦ (mul_pos (cascadeFactor_pos hm hK) (exp_pos _)).le) fun K hK ↦ by
      have h1 : cascadeFactor m K ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      have h2 : exp (-L * σ K) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg hL (hσ0 K hK)])
      exact (mul_le_of_le_one_right (cascadeFactor_pos hm hK).le h2).trans h1

end WhiteHole
