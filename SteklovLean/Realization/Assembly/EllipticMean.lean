module

public import Mathlib
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Averages against a radial function

For a function of class `C²` the difference between its value at a point and its average against a fixed radial function is bounded by the
supremum of the Laplacian. Third differences of a smooth function with compact support. No singular integral is used.
-/

noncomputable section
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff
set_option maxHeartbeats 1000000

/-! ### The Green density -/

/-- The flat density of the Green identity. -/
def greenDensity (f h : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z 1 * fderiv ℝ h z 1 + fderiv ℝ f z Complex.I * fderiv ℝ h z Complex.I + h z * Δ f z


theorem laplacian_eq_second {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 +
      fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z Complex.I := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e (v : ℂ) : fderiv ℝ (fun w => fderiv ℝ f w v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  rw [e, e, laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

/-! ### The radial function -/

/-- A smooth radial function supported in the unit disk. -/
def radialTheta (y : ℂ) : ℝ := Real.smoothTransition (1 - ‖y‖^2)

/-- The radial function with `∇Θ = -Φ y`. -/
def radialPhi (y : ℂ) : ℝ := 2 * deriv Real.smoothTransition (1 - ‖y‖^2)

theorem radial_inner_smooth : ContDiff ℝ ∞ fun y : ℂ => 1 - ‖y‖^2 :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

theorem radialTheta_smooth : ContDiff ℝ ∞ radialTheta :=
  Real.smoothTransition.contDiff.comp radial_inner_smooth

theorem radialPhi_smooth : ContDiff ℝ ∞ radialPhi := by
  have h : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp Real.smoothTransition.contDiff).2
  exact contDiff_const.mul (h.comp radial_inner_smooth)

theorem radialTheta_nonneg (y : ℂ) : 0 ≤ radialTheta y := Real.smoothTransition.nonneg _

theorem radialTheta_zero {y : ℂ} (hy : y ∉ closedBall (0:ℂ) 1) : radialTheta y = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hy
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem radialPhi_zero {y : ℂ} (hy : y ∉ closedBall (0:ℂ) 1) : radialPhi y = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hy
  have h : Real.smoothTransition =ᶠ[𝓝 (1 - ‖y‖^2)] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (show 1 - ‖y‖^2 < 0 by nlinarith)] with t ht
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
  rw [radialPhi, h.deriv_eq]
  simp

theorem radialTheta_compact : HasCompactSupport radialTheta :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun _ => radialTheta_zero

theorem radialPhi_compact : HasCompactSupport radialPhi :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun _ => radialPhi_zero

theorem radialTheta_fderiv (y w : ℂ) :
    fderiv ℝ radialTheta y w = -(radialPhi y * (y.re * w.re + y.im * w.im)) := by
  have h1 : HasFDerivAt (fun y : ℂ => 1 - ‖y‖^2) (-(2 • (innerSL ℝ y))) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 - ‖y‖^2))
      (1 - ‖y‖^2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h3 := h2.comp_hasFDerivAt y h1
  change fderiv ℝ (Real.smoothTransition ∘ fun y : ℂ => 1 - ‖y‖^2) y w = _
  rw [h3.fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, innerSL_apply_apply,
    Complex.inner, radialPhi, smul_eq_mul, nsmul_eq_mul]
  simp
  ring

/-- The Green identity for a function of class `C²`. -/
theorem plane_green_two {f h : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) : ∫ z, greenDensity f h z = 0 := by
  have hf1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hh1 : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hg (v : ℂ) : ContDiff ℝ 1 (fun w => fderiv ℝ f w v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hg1 (v : ℂ) : Continuous (fun z => fderiv ℝ (fun w => fderiv ℝ f w v) z v) :=
    ((hg v).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcd (v : ℂ) : HasCompactSupport fun z => fderiv ℝ h z v := hc.fderiv_apply (𝕜 := ℝ) v
  have i1 (v : ℂ) : Integrable fun z => h z * fderiv ℝ (fun w => fderiv ℝ f w v) z v :=
    (hh.continuous.mul (hg1 v)).integrable_of_hasCompactSupport hc.mul_right
  have i2 (v : ℂ) : Integrable fun z => fderiv ℝ h z v * fderiv ℝ f z v :=
    ((hh1.clm_apply continuous_const).mul (hf1.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hcd v).mul_right
  have i3 (v : ℂ) : Integrable fun z => h z * fderiv ℝ f z v :=
    (hh.continuous.mul (hf1.clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hp (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (i2 v) (i1 v) (i3 v) (fun z _ => hh.differentiable (by simp) z)
    (fun z _ => (hg v).differentiable (by simp) z)
  have he : greenDensity f h = fun z =>
      (fderiv ℝ h z 1 * fderiv ℝ f z 1 + h z * fderiv ℝ (fun w => fderiv ℝ f w 1) z 1) +
      (fderiv ℝ h z Complex.I * fderiv ℝ f z Complex.I +
        h z * fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z Complex.I) := by
    funext z
    rw [greenDensity, laplacian_eq_second hf.contDiffAt]
    ring
  have h1 (v : ℂ) : ∫ z, (fderiv ℝ h z v * fderiv ℝ f z v +
      h z * fderiv ℝ (fun w => fderiv ℝ f w v) z v) = 0 := by
    rw [integral_add (i2 v) (i1 v), hp v]; ring
  rw [he]
  refine (integral_add ((i2 1).add (i1 1)) ((i2 Complex.I).add (i1 Complex.I))).trans ?_
  have a1 := h1 1
  have a2 := h1 Complex.I
  simp only [Pi.add_apply]
  rw [a1, a2, add_zero]

/-! ### Affine changes of variable -/

theorem fderiv_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {x z : ℂ}
    {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • z)) :
    fderiv ℝ (fun y : ℂ => f (x + t • y)) z = t • fderiv ℝ f (x + t • z) := by
  have h1 : HasFDerivAt (fun y : ℂ => x + t • y) (t • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul t).const_add x
  have h2 := hf.hasFDerivAt.comp z h1
  change fderiv ℝ (f ∘ fun y : ℂ => x + t • y) z = _
  rw [h2.fderiv]
  ext w
  simp

theorem scaled_contDiff (x : ℂ) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun y : ℂ => x + t • y :=
  contDiff_const.add (contDiff_id.const_smul t)

/-- The Laplacian through the second derivative. -/
theorem laplacian_eq_fderiv_two (f : ℂ → ℝ) (z : ℂ) : Δ f z =
    fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

theorem fderiv_two_scaled {f : ℂ → ℝ} {x z : ℂ} {t : ℝ} (hf : ContDiffAt ℝ 2 f (x + t • z)) :
    fderiv ℝ (fderiv ℝ fun y : ℂ => f (x + t • y)) z =
      t^2 • fderiv ℝ (fderiv ℝ f) (x + t • z) := by
  have h1 : fderiv ℝ (fun y : ℂ => f (x + t • y)) =ᶠ[𝓝 z]
      fun y => t • fderiv ℝ f (x + t • y) := by
    have hev := hf.eventually (by simp)
    have hc : ContinuousAt (fun y : ℂ => x + t • y) z :=
      (scaled_contDiff x t (n := 0)).continuous.continuousAt
    filter_upwards [hc.eventually hev] with y hy
    exact fderiv_scaled (hy.differentiableAt (by simp))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (x + t • z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fun y : ℂ => fderiv ℝ f (x + t • y)) z :=
    hd.comp z ((scaled_contDiff x t (n := 1)).differentiable (by simp) z)
  rw [h1.fderiv_eq, fderiv_fun_const_smul hd2, fderiv_scaled hd, smul_smul, sq]

theorem laplacian_scaled {f : ℂ → ℝ} {x z : ℂ} {t : ℝ} (hf : ContDiffAt ℝ 2 f (x + t • z)) :
    Δ (fun y : ℂ => f (x + t • y)) z = t^2 * Δ f (x + t • z) := by
  rw [laplacian_eq_fderiv_two, laplacian_eq_fderiv_two, fderiv_two_scaled hf]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-! ### The average -/

/-- The average of `v` at the scale `t`, without normalization. -/
def radialMean (v : ℂ → ℝ) (x : ℂ) (t : ℝ) : ℝ := ∫ y, radialPhi y * v (x + t • y)

theorem radialMean_hasDerivAt {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v) (x : ℂ) (t : ℝ) :
    HasDerivAt (radialMean v x) (∫ y, radialPhi y * fderiv ℝ v (x + t • y) y) t := by
  have hv1 : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (|t|+1)).exists_bound_of_continuousOn hv1.continuousOn
  have hcont (s : ℝ) : Continuous fun y : ℂ => x + s • y :=
    (scaled_contDiff x s (n := 0)).continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => radialPhi y * v (x + s • y))
    (F' := fun s y => radialPhi y * fderiv ℝ v (x + s • y) y)
    (bound := fun y => ‖radialPhi y‖ * C) (ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (radialPhi_smooth.continuous.mul
      (hv.continuous.comp (hcont s))).aestronglyMeasurable)
    ((radialPhi_smooth.continuous.mul (hv.continuous.comp (hcont t))).integrable_of_hasCompactSupport
      radialPhi_compact.mul_right)
    ((radialPhi_smooth.continuous.mul ((hv1.comp (hcont t)).clm_apply
      continuous_id)).aestronglyMeasurable) ?_ ?_ ?_).2
  · refine Eventually.of_forall fun y s hs => ?_
    by_cases hy : y ∈ closedBall (0:ℂ) 1
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
      have hs1 : |s| ≤ |t| + 1 := by
        have h1 : |s - t| < 1 := by simpa [Real.dist_eq] using hs
        have h2 := abs_sub_abs_le_abs_sub s t
        linarith
      have h3 : x + s • y ∈ closedBall x (|t|+1) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg y, abs_nonneg s]
      have h4 := hC _ h3
      calc ‖fderiv ℝ v (x + s • y) y‖ ≤ ‖fderiv ℝ v (x + s • y)‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * 1 := mul_le_mul h4 hy1 (norm_nonneg _) ((norm_nonneg _).trans h4)
        _ = C := mul_one C
    · simp [radialPhi_zero hy]
  · exact ((radialPhi_smooth.continuous.norm).mul continuous_const).integrable_of_hasCompactSupport
      radialPhi_compact.norm.mul_right
  · refine Eventually.of_forall fun y s _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => x + s • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1).const_mul _

/-- The derivative of the average in the scale is an average of the Laplacian. -/
theorem radialMean_deriv {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (x : ℂ) {t : ℝ} (ht : t ≠ 0) :
    ∫ y, radialPhi y * fderiv ℝ v (x + t • y) y = t * ∫ y, radialTheta y * Δ v (x + t • y) := by
  have hf : ContDiff ℝ 2 fun y : ℂ => v (x + t • y) := hv.comp (scaled_contDiff x t)
  have h := plane_green_two hf radialTheta_smooth radialTheta_compact
  have hcont : Continuous fun y : ℂ => x + t • y := (scaled_contDiff x t (n := 0)).continuous
  have hv1 : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  have hL : Continuous (Δ v) := by
    have h2 : Continuous (fderiv ℝ (fderiv ℝ v)) :=
      (hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
    rw [show Δ v = fun z => _ from funext (laplacian_eq_fderiv_two v)]
    exact ((h2.clm_apply continuous_const).clm_apply continuous_const).add
      ((h2.clm_apply continuous_const).clm_apply continuous_const)
  have i1 : Integrable fun y => radialPhi y * fderiv ℝ v (x + t • y) y :=
    (radialPhi_smooth.continuous.mul ((hv1.comp hcont).clm_apply
      continuous_id)).integrable_of_hasCompactSupport radialPhi_compact.mul_right
  have i2 : Integrable fun y => radialTheta y * Δ v (x + t • y) :=
    (radialTheta_smooth.continuous.mul (hL.comp hcont)).integrable_of_hasCompactSupport
      radialTheta_compact.mul_right
  have he : greenDensity (fun y : ℂ => v (x + t • y)) radialTheta = fun y =>
      (-t) * (radialPhi y * fderiv ℝ v (x + t • y) y) +
        t^2 * (radialTheta y * Δ v (x + t • y)) := by
    funext y
    rw [greenDensity, laplacian_scaled hv.contDiffAt,
      fderiv_scaled (hv.differentiable (by simp) _), radialTheta_fderiv, radialTheta_fderiv]
    have hy : fderiv ℝ v (x + t • y) y = y.re * fderiv ℝ v (x + t • y) 1 +
        y.im * fderiv ℝ v (x + t • y) Complex.I := by
      have h1 : y = y.re • (1:ℂ) + y.im • Complex.I := by
        simp only [Complex.real_smul, mul_one, Complex.re_add_im]
      conv_lhs => rw [h1]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h1]
    rw [hy]
    simp only [_root_.smul_apply, smul_eq_mul, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [he, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have h1 : t * (∫ y, radialPhi y * fderiv ℝ v (x + t • y) y) =
      t * (t * ∫ y, radialTheta y * Δ v (x + t • y)) := by linear_combination -h
  exact mul_left_cancel₀ ht h1

/-- **Comparison of a value with an average.** -/
theorem radialMean_sub_le {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (x : ℂ) {G : ℝ}
    (hG : ∀ y ∈ closedBall x 1, |Δ v y| ≤ G) :
    |radialMean v x 1 - (∫ y, radialPhi y) * v x| ≤ G * ∫ y, radialTheta y := by
  have hd := radialMean_hasDerivAt (hv.of_le (by norm_num)) x
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (radialMean v x) _ (zero_lt_one' ℝ)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
  have h0 : radialMean v x 0 = (∫ y, radialPhi y) * v x := by
    rw [radialMean, ← integral_mul_const]; simp
  rw [sub_zero, div_one, h0, radialMean_deriv hv x ht.1.ne'] at he
  rw [← he, abs_mul, abs_of_pos ht.1]
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x (mem_closedBall_self zero_le_one))
  have h1 : |∫ y, radialTheta y * Δ v (x + t • y)| ≤ ∫ y, G * radialTheta y := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((radialTheta_smooth.continuous.integrable_of_hasCompactSupport (μ := volume)
      radialTheta_compact).const_mul G) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ closedBall (0:ℂ) 1
    · rw [norm_mul, Real.norm_of_nonneg (radialTheta_nonneg y), mul_comm]
      refine mul_le_mul_of_nonneg_right (hG _ ?_) (radialTheta_nonneg y)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      have := mem_closedBall_zero_iff.mp hy
      nlinarith [ht.1, ht.2, norm_nonneg y]
    · simp [radialTheta_zero hy]
  rw [integral_const_mul] at h1
  have h2 : 0 ≤ G * ∫ y, radialTheta y := mul_nonneg hG0 (integral_nonneg radialTheta_nonneg)
  calc t * _ ≤ 1 * (G * ∫ y, radialTheta y) :=
        mul_le_mul ht.2.le h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem radialPhi_integral_pos : 0 < ∫ y, radialPhi y := by
  have hmono : Monotone Real.smoothTransition := Real.smoothTransition.monotone
  have hnn (y : ℂ) : 0 ≤ radialPhi y := mul_nonneg two_pos.le hmono.deriv_nonneg
  obtain ⟨r, hr, he⟩ := exists_deriv_eq_slope Real.smoothTransition (zero_lt_one' ℝ)
    (Real.smoothTransition.contDiff (n := 0)).continuous.continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableOn
  have h1 : radialPhi (Real.sqrt (1-r) : ℂ) ≠ 0 := by
    rw [radialPhi, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith [hr.2]), sub_sub_cancel, he]
    simp
  exact radialPhi_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
    radialPhi_compact hnn h1

/-! ### Differences of a smooth function -/

theorem first_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a z, ‖f (z+a) - f z‖ ≤ C * ‖a‖ := by
  obtain ⟨C, hC⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun a z => ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun y _ => hf.differentiable (by simp) y) (fun y _ => hC y) (mem_univ z) (mem_univ (z+a))
  simpa using h

theorem difference_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    {f' : ℂ → ℂ →L[ℝ] E} (hf : ∀ z, HasFDerivAt f (f' z) z) {C : ℝ} (hC : ∀ z, ‖f' z‖ ≤ C)
    (a z : ℂ) : ‖f (z+a) - f z‖ ≤ C * ‖a‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := f)
    (fun y _ => (hf y).hasFDerivWithinAt) (fun y _ => hC y) (mem_univ z) (mem_univ (z+a))
  simpa using h

theorem hasFDerivAt_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : ContDiff ℝ ∞ f) (a z : ℂ) :
    HasFDerivAt (fun z => f (z+a)) (fderiv ℝ f (z+a)) z := by
  exact (hasFDerivAt_comp_add_right a).mpr (hf.differentiable (by simp) (z+a)).hasFDerivAt

theorem second_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b z, ‖(f (z+a+b) - f (z+a)) - (f (z+b) - f z)‖ ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨C, h0, hC⟩ := first_difference (hf.fderiv_right (m := ∞) (by simp)) (hc.fderiv (𝕜 := ℝ))
  refine ⟨C, h0, fun a b z => ?_⟩
  have h := difference_step (f := fun z => f (z+b) - f z)
    (fun z => (hasFDerivAt_shift hf b z).sub (hf.differentiable (by simp) z).hasFDerivAt)
    (fun z => hC b z) a z
  exact h.trans_eq (by ring)

/-- Third differences of a smooth function with compact support. -/
theorem third_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b h z,
      ‖((f (z+h+a+b) - f (z+h+a)) - (f (z+h+b) - f (z+h))) -
        ((f (z+a+b) - f (z+a)) - (f (z+b) - f z))‖ ≤ C * ‖a‖ * ‖b‖ * ‖h‖ := by
  obtain ⟨C, h0, hC⟩ := second_difference (hf.fderiv_right (m := ∞) (by simp))
    (hc.fderiv (𝕜 := ℝ))
  refine ⟨C, h0, fun a b h z => ?_⟩
  have hs (a b z : ℂ) : HasFDerivAt (fun z => f (z+a+b)) (fderiv ℝ f (z+a+b)) z := by
    have := hasFDerivAt_shift hf (a+b) z
    simpa only [add_assoc] using this
  exact difference_step (f := fun z => (f (z+a+b) - f (z+a)) - (f (z+b) - f z))
    (fun z => ((hs a b z).sub (hasFDerivAt_shift hf a z)).sub
      ((hasFDerivAt_shift hf b z).sub (hf.differentiable (by simp) z).hasFDerivAt))
    (fun z => hC a b z) h z

end SteklovLean.Realization.Assembly
