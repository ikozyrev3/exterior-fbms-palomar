module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonCancellation

@[expose] public section

/-! # The actual subtraction-center correction, with truncated cancellation -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_ea8142d3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem normalized_integral_conjugateKernel_shifted_full {r : ℝ}
    (_hr0 : 0 ≤ r) (_hr1 : r < 1) (h : ℝ) :
    (2*Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi,
      circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi))) = 0 := by
  calc
    _ = ∫ y, circleConjugatePoissonKernel r (y-(h : AddCircle (2 * Real.pi))) ∂AddCircle.haarAddCircle := by
      simpa only [AddCircle.coe_sub] using!
        (normalized_circle_integral_eq_centered_interval
          (fun y => circleConjugatePoissonKernel r (y-(h : AddCircle (2 * Real.pi))))).symm
    _ = 0 := by rw [integral_sub_right_eq_self, integral_circleConjugatePoissonKernel]

theorem abs_normalized_integral_conjugateKernel_far_le {r δ h : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hsep : |h| < δ) (hπ : δ+|h| ≤ Real.pi) :
    |(2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi))) +
      (∫ x in δ..Real.pi, circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi))))| ≤
        |h| / (δ-|h|) := by
  let F : ℝ → ℝ := fun x => circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi))
  have hc : Continuous F := (continuous_circleConjugatePoissonKernel hr0.le hr1).comp
    ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_id.sub continuous_const))
  have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-Real.pi) (-δ)) (hc.intervalIntegrable (-δ) δ)
  have h123 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-Real.pi) δ) (hc.intervalIntegrable δ Real.pi)
  have hw := normalized_integral_conjugateKernel_shifted_full hr0.le hr1 h
  change (2*Real.pi)⁻¹ * (∫ x in (-Real.pi)..Real.pi, F x) = 0 at hw
  have he : (2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), F x) + (∫ x in δ..Real.pi, F x)) =
      -((2*Real.pi)⁻¹ * ∫ x in (-δ)..δ, F x) := by
    rw [← h123, ← h12] at hw
    nlinarith
  change |(2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), F x) + (∫ x in δ..Real.pi, F x))| ≤ _
  rw [he, abs_neg]
  exact abs_normalized_integral_conjugateKernel_shifted_le hr0 hr1 hsep hπ

def conjugateCenterCorrectionIntegrand {α : ℝ≥0} (q : Source (AddCircle (2 * Real.pi)) α)
    (r h : ℝ) (θ : AddCircle (2 * Real.pi)) (x : ℝ) : ℝ :=
  circleConjugatePoissonKernel r ((x-h : ℝ) : AddCircle (2 * Real.pi)) *
    (values q θ - values q (θ-(h : AddCircle (2 * Real.pi))))

theorem intervalIntegrable_conjugateCenterCorrection {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ℝ) (θ : AddCircle (2 * Real.pi)) (a b : ℝ) :
    IntervalIntegrable (conjugateCenterCorrectionIntegrand q r h θ) volume a b := by
  exact (((continuous_circleConjugatePoissonKernel hr0 hr1).comp
    ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_id.sub continuous_const))).mul continuous_const).intervalIntegrable a b

/-- Quantitative control of the exact correction retained in the operator
partition. The bound uses cancellation of the signed kernel integral. -/
theorem abs_normalized_conjugateCenterCorrection_far_le {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r δ h : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hsep : |h| < δ) (hπ : δ+|h| ≤ Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    |(2*Real.pi)⁻¹ * ((∫ x in (-Real.pi)..(-δ), conjugateCenterCorrectionIntegrand q r h θ x) +
      (∫ x in δ..Real.pi, conjugateCenterCorrectionIntegrand q r h θ x))| ≤
      (|h| / (δ-|h|)) * (‖q‖ * |h| ^ (α : ℝ)) := by
  have hhπ : |h| ≤ Real.pi := by linarith [abs_nonneg h]
  have hn : ‖(h : AddCircle (2 * Real.pi))‖ = |h| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (show 2*Real.pi ≠ 0 by positivity)).mpr
    simpa only [abs_of_pos (show 0 < 2*Real.pi by positivity), mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hhπ
  have hd : dist θ (θ-(h : AddCircle (2 * Real.pi))) = |h| := by
    rw [dist_eq_norm]
    have he : θ-(θ-(h : AddCircle (2 * Real.pi))) = (h : AddCircle (2 * Real.pi)) := by abel
    rw [he, hn]
  have hq := values_holder_bound q θ (θ-(h : AddCircle (2 * Real.pi)))
  rw [hd] at hq
  unfold conjugateCenterCorrectionIntegrand
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← add_mul, ← mul_assoc, abs_mul]
  exact mul_le_mul (abs_normalized_integral_conjugateKernel_far_le hr0 hr1 hsep hπ) hq
    (abs_nonneg _) (div_nonneg (abs_nonneg _) (sub_pos.mpr hsep).le)

end Steklov.Realization.Analytic.Holder
