module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonBoundaryMoment
public import SteklovLean.Realization.Analytic.Holder.CircleSmoothSynthesis

@[expose] public section

/-! # The actual Poisson boundary error has the original Hölder rate -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_578a7689_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoisson_source_centered {α : ℝ≥0} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonFamily r (sourceToContinuousCLM α q) θ - values q θ =
      (2*Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        circlePoissonKernel r (x : AddCircle (2 * Real.pi)) *
          (values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ) := by
  have hP := continuous_circlePoissonKernel hr0 hr1
  have hq := (values q).continuous.comp (continuous_const.sub continuous_id :
    Continuous (fun y : AddCircle (2 * Real.pi) => θ-y))
  have hi : Integrable (fun y => circlePoissonKernel r y * values q (θ-y)) AddCircle.haarAddCircle :=
    (hP.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => circlePoissonKernel r y * values q θ) AddCircle.haarAddCircle :=
    (hP.mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace (fun y => circlePoissonKernel r y * values q θ))
  rw [circlePoissonFamily_eq hr0 hr1]
  change (∫ y, circlePoissonKernel r y * values q (θ-y) ∂AddCircle.haarAddCircle) - values q θ = _
  rw [← normalized_circle_integral_eq_centered_interval
    (fun y => circlePoissonKernel r y * (values q (θ-y)-values q θ))]
  simp_rw [mul_sub]
  rw [integral_sub hi hj, integral_mul_const, integral_circlePoissonKernel hr0 hr1, one_mul]

theorem abs_circlePoisson_source_boundary_error_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {r : ℝ} (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (θ : AddCircle (2 * Real.pi)) :
    |circlePoissonFamily r (sourceToContinuousCLM α q) θ - values q θ| ≤
      poissonHolderBoundaryConstant α * ‖q‖ * (1-r)^(α : ℝ) := by
  have hr : 0 ≤ r := by linarith
  have hb : ∀ᵐ x : ℝ, x ∈ Ioc (-Real.pi) Real.pi →
      ‖circlePoissonKernel r (x : AddCircle (2 * Real.pi)) *
        (values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ)‖ ≤
        ‖q‖ * poissonHolderMomentIntegrand α r x := by
    apply Filter.Eventually.of_forall
    intro x hx
    have hn : ‖(x : AddCircle (2 * Real.pi))‖ = |x| := by
      apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (show 2*Real.pi ≠ 0 by positivity)).mpr
      simpa only [abs_of_pos (show 0 < 2*Real.pi by positivity),
        mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using abs_le.mpr ⟨hx.1.le,hx.2⟩
    have hd : dist (θ-(x : AddCircle (2 * Real.pi))) θ = |x| := by
      rw [dist_eq_norm]
      have he : (θ-(x : AddCircle (2 * Real.pi)))-θ = -(x : AddCircle (2 * Real.pi)) := by abel
      rw [he, norm_neg, hn]
    have h := values_holder_bound q (θ-(x : AddCircle (2 * Real.pi))) θ
    rw [hd] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (circlePoissonKernel_nonneg hr hr1 _)]
    exact (mul_le_mul_of_nonneg_left h (circlePoissonKernel_nonneg hr hr1 _)).trans_eq
      (by unfold poissonHolderMomentIntegrand; ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])
    hb (((continuous_poissonHolderMomentIntegrand α hr hr1).intervalIntegrable (-Real.pi) Real.pi).const_mul ‖q‖)
  rw [circlePoisson_source_centered hr hr1 q θ, abs_mul, abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹)]
  apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
  rw [intervalIntegral.integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (normalized_poissonHolderMoment_le hα1 hr0 hr1) (norm_nonneg q)
  nlinarith only [h]

theorem norm_circlePoisson_source_boundary_error_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {r : ℝ} (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) :
    ‖circlePoissonFamily r (sourceToContinuousCLM α q) - sourceToContinuousCLM α q‖ ≤
      poissonHolderBoundaryConstant α * ‖q‖ * (1-r)^(α : ℝ) := by
  apply (ContinuousMap.norm_le _ (by positivity [poissonHolderBoundaryConstant_nonneg hα1])).mpr
  intro θ
  exact abs_circlePoisson_source_boundary_error_le hα1 hr0 hr1 q θ

end Steklov.Realization.Analytic.Holder
