module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonJointHolder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMixedHolder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialPropagation

@[expose] public section

/-! # All actual second Poisson derivatives in the full joint Hölder carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_273c596a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonMixedJointHolderCLM {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  (halfCylinderPoissonHolderCLM hα1).comp (poissonMixedBoundaryHolderCLM hα0 hα1)

@[simp] theorem poissonMixedJointHolderCLM_values {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleC2Jet α)
    (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    values (poissonMixedJointHolderCLM hα0 hα1 f) p = halfCylinderPoissonJetMixed hα0 f p := by
  have he : sourceToContinuousCLM α (poissonMixedBoundaryHolderCLM hα0 hα1 f) =
      (halfCylinderPoissonJetMixed hα0 f).curry ⟨0, by simp⟩ := by
    ext θ
    exact poissonMixedBoundaryHolderCLM_values hα0 hα1 f θ
  change halfCylinderPoisson (sourceToContinuousCLM α (poissonMixedBoundaryHolderCLM hα0 hα1 f)) p = _
  rw [he]
  exact congrArg (fun F : C(AddCircle (2 * Real.pi), ℝ) => F p.2)
    (halfCylinderPoissonJetMixed_propagation hα0 f p.1)

theorem norm_poissonMixedJointHolderCLM_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖poissonMixedJointHolderCLM hα0 hα1‖ ≤
      poissonJointHolderConstant α * conjugateHolderNormConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (poissonJointHolderConstant_nonneg α) (conjugateHolderNormConstant_nonneg hα0))
  intro f
  apply (norm_halfCylinderPoissonHolderSource_le hα1 _).trans
  have hb := ((poissonMixedBoundaryHolderCLM hα0 hα1).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_poissonMixedBoundaryHolderCLM_le hα0 hα1) (norm_nonneg f))
  exact (mul_le_mul_of_nonneg_left hb (poissonJointHolderConstant_nonneg α)).trans_eq (by ring)


def poissonSecondAngularJointHolderCLM {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  (halfCylinderPoissonHolderCLM hα1).comp (circleC2SecondProjectionCLM α)

def poissonSecondRadialJointHolderCLM {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  -poissonSecondAngularJointHolderCLM hα1

@[simp] theorem poissonSecondRadialJointHolderCLM_values {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (f : CircleC2Jet α) (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    values (poissonSecondRadialJointHolderCLM hα1 f) p = halfCylinderPoissonJetSecondRadial f p := rfl

theorem norm_poissonSecondAngularJointHolderCLM_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    ‖poissonSecondAngularJointHolderCLM hα1‖ ≤ poissonJointHolderConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _ (poissonJointHolderConstant_nonneg α)
  intro f
  exact (norm_halfCylinderPoissonHolderSource_le hα1 f.val.2.2).trans
    (mul_le_mul_of_nonneg_left (circleC2Jet_second_norm_le f) (poissonJointHolderConstant_nonneg α))

theorem norm_poissonSecondRadialJointHolderCLM_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    ‖poissonSecondRadialJointHolderCLM hα1‖ ≤ poissonJointHolderConstant α := by
  rw [poissonSecondRadialJointHolderCLM, norm_neg]
  exact norm_poissonSecondAngularJointHolderCLM_le hα1


end Steklov.Realization.Analytic.Holder
