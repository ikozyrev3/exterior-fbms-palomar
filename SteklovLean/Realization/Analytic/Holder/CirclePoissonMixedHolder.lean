module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugateBoundaryHolderCLM
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMixedBounded

@[expose] public section

/-! # The genuine mixed trace in the complete Hölder carrier, without exponent loss -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_6f8a653b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonMixedBoundaryHolderCLM {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  -((circleConjugateBoundaryHolderCLM hα0 hα1).comp (circleC2SecondProjectionCLM α))

@[simp] theorem poissonMixedBoundaryHolderCLM_values {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    values (poissonMixedBoundaryHolderCLM hα0 hα1 f) θ =
      halfCylinderPoissonJetMixed hα0 f (⟨0, by simp⟩, θ) := by
  change -circleConjugatePoissonBoundary hα0 f.val.2.2 θ = _
  exact (halfCylinderPoissonJetMixed_boundary hα0 f θ).symm

theorem norm_poissonMixedBoundaryHolderCLM_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖poissonMixedBoundaryHolderCLM hα0 hα1‖ ≤ conjugateHolderNormConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _ (conjugateHolderNormConstant_nonneg hα0)
  intro f
  change ‖-circleConjugateBoundarySource hα0 hα1 f.val.2.2‖ ≤ _
  rw [norm_neg]
  exact (norm_circleConjugateBoundarySource_le hα0 hα1 f.val.2.2).trans
    (mul_le_mul_of_nonneg_left (circleC2Jet_second_norm_le f) (conjugateHolderNormConstant_nonneg hα0))


end Steklov.Realization.Analytic.Holder
