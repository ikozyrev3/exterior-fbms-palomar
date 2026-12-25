module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.IntervalC1Jet
public import SteklovLean.Realization.Analytic.NeckHalfC2Restriction

@[expose] public section

/-! Genuine norm-contracting restriction of compatible circle C1 jets to the half interval. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

abbrev HalfIntervalC1Jet (α : ℝ≥0) :=
  IntervalC1Jet (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) α

def halfCircleC1RestrictionCLM (α : ℝ≥0) : CircleC1Jet α →L[ℝ] HalfIntervalC1Jet α :=
  let i := (circleC1JetSubmodule α).subtypeL
  let A := (halfCircleContinuousRestrictionCLM.comp ((sourceToContinuousCLM α).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp i))).prod
      ((halfCircleSourceRestrictionCLM α).comp ((ContinuousLinearMap.snd ℝ _ _).comp i))
  A.codRestrict (intervalC1Submodule (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) α) (fun F => by
    intro x y
    change values F.val.1 (y.val : AddCircle (2*Real.pi))-values F.val.1 (x.val : AddCircle (2*Real.pi)) =
      intervalIntegralCLM _ x.val y.val (restrictContinuous _ _
        (fun t : ℝ => values F.val.2 (t : AddCircle (2*Real.pi)))
        (continuous_circleRealLift (sourceToContinuousCLM α F.val.2)))
    have he := intervalIntegral_restrictContinuous
      (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos])
      (fun t : ℝ => values F.val.2 (t : AddCircle (2*Real.pi)))
      (continuous_circleRealLift (sourceToContinuousCLM α F.val.2)) x y
    have hd := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => circleC1Jet_hasDerivAt F t)
      ((continuous_circleRealLift (sourceToContinuousCLM α F.val.2)).intervalIntegrable x.val y.val)).symm
    exact hd.trans he.symm)

theorem halfCircleC1RestrictionCLM_value (α : ℝ≥0) (F : CircleC1Jet α) (x : NeckHalfAngle) :
    (halfCircleC1RestrictionCLM α F).val.1 x = values F.val.1 (x.val : AddCircle (2*Real.pi)) := rfl


theorem norm_halfCircleC1RestrictionCLM_apply_le (α : ℝ≥0) (F : CircleC1Jet α) :
    ‖halfCircleC1RestrictionCLM α F‖ ≤ ‖F‖ := by
  have h0 : ‖halfCircleContinuousRestrictionCLM (sourceToContinuousCLM α F.val.1)‖ ≤ ‖F.val.1‖ := by
    apply (norm_halfCircleContinuousRestrictionLinear_le _).trans
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro θ
    exact abs_values_le_norm F.val.1 θ
  have h1 := norm_nonexpandingSourcePullback_le halfAngleInclusionMap halfCircleInterval_isometry.lipschitzWith F.val.2
  exact max_le_max h0 h1

end Steklov.Realization.Analytic.Neck
