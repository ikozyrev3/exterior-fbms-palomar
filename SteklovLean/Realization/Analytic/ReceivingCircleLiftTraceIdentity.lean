module

public import SteklovLean.Realization.Analytic.FilledNativeCircleNormalIdentity
public import SteklovLean.Realization.Analytic.OtherCutConormalEstimate
public import SteklovLean.Realization.Analytic.ReceivingNativeCircleJets

@[expose] public section

/-! At a receiving FULL interior circle separated from the seed support,
the genuine correction jets are EXACT traces of the SAME complete lift.
The source radius/centre and receiving radius/centre stay distinct. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f80f4a10_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem receivingNativeCircleJets_same_lift_of_separation {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 t1 : Ici (filledDoublingA d)) (θ0 θ1 : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (hS : 0<S) (hS1 : S≤1)
    (Z : Set (filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val,θ1)))
    (hcircle : ∀ θ, holePolarPoint S 1 θ∈filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val,θ1))
    (hCZ : ∀ θ, (⟨holePolarPoint S 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val,θ1))∈Z)
    (hinterior : ∀ θ, filledDoublingA d<
      (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1)
    (hsep : 2+filledDoublingScale d t0.val*(S/filledDoublingScale d t1.val)<
      filledDoublingScale d t0.val*dist (t1.val,(θ1 : AddCircle (2*Real.pi))) (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    ∀ θ : AddCircle (2*Real.pi),
      let p := filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t1.val) (t1.val,θ1)
        ⟨holePolarPoint S 1 θ,hcircle θ⟩
      ((receivingNativeCircleValueJet hd0 hd hα1 hδ hδ1 t1 θ1 C U hS.le Z hcircle hCZ hinterior).val.1 θ=
        filledHomogeneousQuotient hd hα1 hδ hδ1 t0 θ0 R f C U p) ∧
      (values (receivingNativeCircleConormalJet hd0 hd hα1 hδ hδ1 t1 θ1 C U hS.le hS1 Z hcircle hCZ hinterior).val.1 θ=
        filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val,θ1) θ S
          (filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U)) := by
  intro θ
  let p := filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t1.val) (t1.val,θ1)
    ⟨holePolarPoint S 1 θ,hcircle θ⟩
  have hp : 2≤filledDoublingScale d t0.val*dist (p.1.val,p.2) (t0.val,(θ0 : AddCircle (2*Real.pi))) :=
    (otherCut_strict_support_separation hd0 hd t0 t1 θ0 θ1 hS.le θ hsep).le
  constructor
  · exact (receivingNativeCircleValueJet_reading hd0 hd hα1 hδ hδ1 t1 θ1 C U hS.le Z hcircle hCZ hinterior θ).trans
      (filledHomogeneousQuotient_value_of_separation hd0 hd hα1 hδ hδ1 t0 θ0 f C U p hp).symm
  · rw [receivingNativeCircleConormalJet_factor,
      filledNativeCircleNormalJet_value hd0 hd hα1 hδ hδ1 t1 θ1 C U hS.le Z hcircle hCZ hinterior θ]
    simpa only [mul_assoc] using
      (otherCut_homogeneous_conormal_identity hd0 hd hα1 hδ hδ1 t0 t1 θ0 θ1 f C U hS.le θ hsep (hinterior θ)).symm

end Steklov.Realization.Analytic
