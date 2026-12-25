module

public import SteklovLean.Realization.Analytic.Holder.CircleIntegral
public import SteklovLean.Realization.Analytic.Holder.IntervalIntegral
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! # Actual bounded linear slice and integral readings of the joint neck Hölder carrier -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_e09470f9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckSourceEvalCLM (S : ℝ) (α : ℝ≥0) (p : AngularCylinder S) : Source (AngularCylinder S) α →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM (R := ℝ) p).comp (sourceToContinuousCLM α)

def neckSourceAngularSliceCLM {S : ℝ} (α : ℝ≥0) (t : Set.Icc (-S) S) :
    Source (AngularCylinder S) α →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  (cylinderSliceCLM t).comp (sourceToContinuousCLM α)

def neckSourceHeightSliceLinear (S : ℝ) (α : ℝ≥0) (θ : AddCircle (2 * Real.pi)) :
    Source (AngularCylinder S) α →ₗ[ℝ] (Set.Icc (-S) S →ᵇ ℝ) where
  toFun q := BoundedContinuousFunction.mkOfCompact
    ⟨fun t => values q (t, θ), (values q).continuous.comp (continuous_id.prodMk continuous_const)⟩
  map_add' := by intro q r; rfl
  map_smul' := by intro c q; rfl

theorem norm_neckSourceHeightSliceLinear_le (S : ℝ) (α : ℝ≥0) (θ : AddCircle (2 * Real.pi))
    (q : Source (AngularCylinder S) α) : ‖neckSourceHeightSliceLinear S α θ q‖ ≤ ‖q‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
  intro t
  exact abs_values_le_norm q (t, θ)

def neckSourceHeightSliceCLM (S : ℝ) (α : ℝ≥0) (θ : AddCircle (2 * Real.pi)) :
    Source (AngularCylinder S) α →L[ℝ] (Set.Icc (-S) S →ᵇ ℝ) :=
  (neckSourceHeightSliceLinear S α θ).mkContinuous 1 (by
    intro q
    simpa only [one_mul] using norm_neckSourceHeightSliceLinear_le S α θ q)

abbrev NeckHolderPair (S : ℝ) (α : ℝ≥0) := Source (AngularCylinder S) α × Source (AngularCylinder S) α

def neckRadialDefectCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (θ : AddCircle (2 * Real.pi)) (x y : Set.Icc (-S) S) : NeckHolderPair S α →L[ℝ] ℝ :=
  ((neckSourceEvalCLM S α (y, θ)-neckSourceEvalCLM S α (x, θ)).comp (ContinuousLinearMap.fst ℝ _ _)) -
    (((intervalIntegralCLM (by linarith : -S ≤ S) x.val y.val).comp (neckSourceHeightSliceCLM S α θ)).comp
      (ContinuousLinearMap.snd ℝ _ _))

def neckAngularDefectCLM (S : ℝ) (α : ℝ≥0) (t : Set.Icc (-S) S) (θ : ℝ) :
    NeckHolderPair S α →L[ℝ] ℝ :=
  ((neckSourceEvalCLM S α (t, (θ : AddCircle (2 * Real.pi)))-neckSourceEvalCLM S α (t, 0)).comp
    (ContinuousLinearMap.fst ℝ _ _)) -
    (((circleLiftIntegralCLM θ).comp (neckSourceAngularSliceCLM α t)).comp (ContinuousLinearMap.snd ℝ _ _))

end Steklov.Realization.Analytic.Neck
