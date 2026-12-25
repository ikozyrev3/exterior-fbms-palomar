module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.Holder.IntervalJetOfFunction
public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback
public import SteklovLean.Realization.Analytic.NeckHalfCircleFold

@[expose] public section

/-! Actual norm-contracting restriction of periodic C2 jets to the half-angle interval. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def halfAngleInclusionMap : C(NeckHalfAngle,AddCircle (2*Real.pi)) :=
  ⟨fun x => (x.val : AddCircle (2*Real.pi)),halfCircleInterval_isometry.continuous⟩

def halfCircleContinuousRestrictionLinear : C(AddCircle (2*Real.pi),ℝ) →ₗ[ℝ] (NeckHalfAngle →ᵇ ℝ) where
  toFun F := restrictContinuous (-(Real.pi/2)) (Real.pi/2)
    (fun x : ℝ => F (x : AddCircle (2*Real.pi))) (continuous_circleRealLift F)
  map_add' F G := by ext x; rfl
  map_smul' c F := by ext x; rfl

theorem norm_halfCircleContinuousRestrictionLinear_le (F : C(AddCircle (2*Real.pi),ℝ)) :
    ‖halfCircleContinuousRestrictionLinear F‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  exact F.norm_coe_le_norm (x.val : AddCircle (2*Real.pi))

def halfCircleContinuousRestrictionCLM : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] (NeckHalfAngle →ᵇ ℝ) :=
  halfCircleContinuousRestrictionLinear.mkContinuous 1 (fun F => by
    simpa only [one_mul] using norm_halfCircleContinuousRestrictionLinear_le F)

def halfCircleSourceRestrictionCLM (α : ℝ≥0) : Source (AddCircle (2*Real.pi)) α →L[ℝ] Source NeckHalfAngle α :=
  nonexpandingSourcePullbackCLM α halfAngleInclusionMap halfCircleInterval_isometry.lipschitzWith

def halfCircleC2RestrictionCLM (α : ℝ≥0) :
    CircleC2Jet α →L[ℝ] IntervalJet (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) α :=
  let i := (circleC2JetSubmodule α).subtypeL
  let R := halfCircleContinuousRestrictionCLM
  let A := (R.comp ((ContinuousLinearMap.fst ℝ _ _).comp i)).prod
    ((R.comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp i))).prod
      ((halfCircleSourceRestrictionCLM α).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp i))))
  A.codRestrict (jetSubmodule (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) α) (fun F => by
    intro x y
    constructor
    · change F.val.1 (y.val : AddCircle (2*Real.pi))-F.val.1 (x.val : AddCircle (2*Real.pi)) =
        intervalIntegralCLM _ x.val y.val (restrictContinuous _ _
          (fun t : ℝ => F.val.2.1 (t : AddCircle (2*Real.pi))) (continuous_circleRealLift F.val.2.1))
      rw [intervalIntegral_restrictContinuous]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => circleC2Jet_first_hasDerivAt F t)
        ((continuous_circleRealLift F.val.2.1).intervalIntegrable x.val y.val)).symm
    · change F.val.2.1 (y.val : AddCircle (2*Real.pi))-F.val.2.1 (x.val : AddCircle (2*Real.pi)) =
        intervalIntegralCLM _ x.val y.val (restrictContinuous _ _
          (fun t : ℝ => values F.val.2.2 (t : AddCircle (2*Real.pi)))
          (continuous_circleRealLift (sourceToContinuousCLM α F.val.2.2)))
      have he := intervalIntegral_restrictContinuous
        (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos])
        (fun t : ℝ => values F.val.2.2 (t : AddCircle (2*Real.pi)))
        (continuous_circleRealLift (sourceToContinuousCLM α F.val.2.2)) x y
      have hd := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => circleC2Jet_second_hasDerivAt F t)
        ((continuous_circleRealLift (sourceToContinuousCLM α F.val.2.2)).intervalIntegrable x.val y.val)).symm
      exact hd.trans he.symm)


theorem norm_halfCircleC2RestrictionCLM_apply_le (α : ℝ≥0) (F : CircleC2Jet α) :
    ‖halfCircleC2RestrictionCLM α F‖ ≤ ‖F‖ := by
  have h0 := norm_halfCircleContinuousRestrictionLinear_le F.val.1
  have h1 := norm_halfCircleContinuousRestrictionLinear_le F.val.2.1
  have h2 := norm_nonexpandingSourcePullback_le halfAngleInclusionMap halfCircleInterval_isometry.lipschitzWith F.val.2.2
  exact max_le_max h0 (max_le_max h1 h2)

end Steklov.Realization.Analytic.Neck
