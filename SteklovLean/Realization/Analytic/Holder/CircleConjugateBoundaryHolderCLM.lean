module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonHolder
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonLinearity

@[expose] public section

/-! # The genuine boundary singular transform is bounded on the original Hölder carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_0cb1808b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def conjugateHolderNormConstant (α : ℝ≥0) : ℝ :=
  max (conjugateHolderSupConstant α) (conjugateHolderSeminormConstant α)

theorem conjugateHolderNormConstant_nonneg {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) :
    0 ≤ conjugateHolderNormConstant α :=
  (conjugateHolderSupConstant_nonneg hα0).trans (le_max_left _ _)

/-- The values are the original singular integral and the Hölder graph
compatibility is constructed from its proved intrinsic estimate. -/
def circleConjugateBoundarySource {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) : Source (AddCircle (2 * Real.pi)) α :=
  ofBounded (BoundedContinuousFunction.mkOfCompact (circleConjugatePoissonBoundary hα0 q))
    (conjugateHolderSeminormConstant α * ‖q‖)
    (circleConjugatePoissonBoundary_holder hα0 hα1 q)

@[simp] theorem circleConjugateBoundarySource_values {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (θ : AddCircle (2 * Real.pi)) :
    values (circleConjugateBoundarySource hα0 hα1 q) θ = circleConjugatePoissonBoundary hα0 q θ := rfl

theorem norm_circleConjugateBoundarySource_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) :
    ‖circleConjugateBoundarySource hα0 hα1 q‖ ≤ conjugateHolderNormConstant α * ‖q‖ := by
  apply (norm_ofBounded_le _ (mul_nonneg (conjugateHolderSeminormConstant_nonneg hα0 hα1) (norm_nonneg q)) _).trans
  apply max_le
  · have hb : ‖BoundedContinuousFunction.mkOfCompact (circleConjugatePoissonBoundary hα0 q)‖ ≤ conjugateHolderSupConstant α * ‖q‖ := by
      change ‖circleConjugatePoissonBoundary hα0 q‖ ≤ conjugateHolderSupConstant α * ‖q‖
      apply (ContinuousMap.norm_le _ (mul_nonneg (conjugateHolderSupConstant_nonneg hα0) (norm_nonneg q))).mpr
      intro θ
      exact abs_circleConjugatePoissonClosed_le hα0 q (⟨1, by norm_num⟩, θ)
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg q))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg q)

theorem circleConjugateBoundarySource_add {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q q' : Source (AddCircle (2 * Real.pi)) α) :
    circleConjugateBoundarySource hα0 hα1 (q+q') =
      circleConjugateBoundarySource hα0 hα1 q + circleConjugateBoundarySource hα0 hα1 q' := by
  apply source_ext
  intro θ
  change circleConjugateBoundaryCLM hα0 (q+q') θ =
    circleConjugateBoundaryCLM hα0 q θ + circleConjugateBoundaryCLM hα0 q' θ
  rw [map_add]
  rfl

theorem circleConjugateBoundarySource_smul {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (c : ℝ)
    (q : Source (AddCircle (2 * Real.pi)) α) :
    circleConjugateBoundarySource hα0 hα1 (c • q) = c • circleConjugateBoundarySource hα0 hα1 q := by
  apply source_ext
  intro θ
  change circleConjugateBoundaryCLM hα0 (c • q) θ = c * circleConjugateBoundaryCLM hα0 q θ
  rw [map_smul]
  rfl

def circleConjugateBoundaryHolderLinear {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    Source (AddCircle (2 * Real.pi)) α →ₗ[ℝ] Source (AddCircle (2 * Real.pi)) α where
  toFun := circleConjugateBoundarySource hα0 hα1
  map_add' := circleConjugateBoundarySource_add hα0 hα1
  map_smul' := circleConjugateBoundarySource_smul hα0 hα1

def circleConjugateBoundaryHolderCLM {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    Source (AddCircle (2 * Real.pi)) α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  (circleConjugateBoundaryHolderLinear hα0 hα1).mkContinuous (conjugateHolderNormConstant α)
    (norm_circleConjugateBoundarySource_le hα0 hα1)


/-- Exact value-level compatibility with the previously proved genuine
continuous-target singular transform. -/
theorem circleConjugateBoundaryHolderCLM_toContinuous {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) :
    sourceToContinuousCLM α (circleConjugateBoundaryHolderCLM hα0 hα1 q) = circleConjugateBoundaryCLM hα0 q := by
  ext θ
  rfl

end Steklov.Realization.Analytic.Holder
