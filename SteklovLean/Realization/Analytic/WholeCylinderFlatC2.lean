module

public import SteklovLean.Realization.Analytic.NeckContinuousPartials
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedDerivative
public import SteklovLean.Realization.Analytic.WholeCylinderFlatReverseMixed

@[expose] public section

/-! Genuine joint C2 regularity of the actual whole-line flat solution,
from all six actual coordinate derivative identities and continuous Hessians. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3787c9d7_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def wholeCylinderFlatLift {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (p : ℝ × ℝ) : ℝ :=
  wholeCylinderFlatCircle q false p.1 (p.2 : AddCircle (2*Real.pi))

theorem contDiff_two_wholeCylinderFlatLift {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) :
    ContDiff ℝ 2 (wholeCylinderFlatLift q) := by
  let R : (ℝ × ℝ) → GlobalAngularCylinder := fun p => (p.1,(p.2 : AddCircle (2*Real.pi)))
  have hR : Continuous R := continuous_fst.prodMk ((AddCircle.continuous_mk' _).comp continuous_snd)
  have hrr : Continuous (fun p : ℝ × ℝ => globalSymmetricPoissonDefect q p.1
      (p.2 : AddCircle (2*Real.pi))) := by
    have h := (continuous_globalSymmetricPoissonDefect hα q).comp hR
    dsimp only [Function.comp_def,R] at h
    exact h
  have hm : Continuous (fun p : ℝ × ℝ => globalPoissonMixedDefectBochner q p.1
      (p.2 : AddCircle (2*Real.pi))) := by
    have he : (fun p : ℝ × ℝ => globalPoissonMixedDefectBochner q p.1
        (p.2 : AddCircle (2*Real.pi)))=fun p => globalPoissonMixedDefectIntegral q p.1
        (p.2 : AddCircle (2*Real.pi)) :=
      funext (fun p => globalPoissonMixedDefectBochner_value hα q _ _)
    rw [he]
    have h := (continuous_globalPoissonMixedDefectIntegral hα q).comp hR
    dsimp only [Function.comp_def,R] at h
    exact h
  have haa : Continuous (fun p : ℝ × ℝ => wholeCylinderFlatAngularHessian q p.1
      (p.2 : AddCircle (2*Real.pi))) := by
    have h := (values q).continuous.comp hR
    dsimp only [Function.comp_def,R] at h
    exact h.sub hrr
  apply contDiffOn_univ.mp
  apply contDiffOn_two_of_continuous_coordinate_seconds isOpen_univ
    hrr.continuousOn hm.continuousOn hm.continuousOn haa.continuousOn
    (g := fun p => wholeCylinderFlatCircle q true p.1 (p.2 : AddCircle (2*Real.pi)))
    (h := fun p => wholeCylinderFlatAngularCircle hα q hq p.1 (p.2 : AddCircle (2*Real.pi)))
  · intro p _
    exact (ContinuousMap.evalCLM ℝ (p.2 : AddCircle (2*Real.pi))).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_wholeCylinderFlatCircle hα q p.1)
  · intro p _
    exact hasDerivAt_angular_wholeCylinderFlatCircle hα q hq p.1 p.2
  · intro p _
    exact (ContinuousMap.evalCLM ℝ (p.2 : AddCircle (2*Real.pi))).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_wholeCylinderFlatCircleFirst hα q p.1)
  · intro p _
    exact hasDerivAt_angular_wholeCylinderFlatCircleFirst hα q p.1 p.2
  · intro p _
    exact (ContinuousMap.evalCLM ℝ (p.2 : AddCircle (2*Real.pi))).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_radial_wholeCylinderFlatAngularCircle hα q hq p.1)
  · intro p _
    exact hasDerivAt_angular_wholeCylinderFlatAngularCircle hα q hq p.1 p.2


end Steklov.Realization.Analytic
