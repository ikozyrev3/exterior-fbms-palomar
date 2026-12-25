module

public import SteklovLean.Realization.Analytic.NeckHalfC2Restriction

@[expose] public section

/-! Norm-preserving reflection extension for Holder data on the half angle interval. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def halfAngleFoldMap : C(AddCircle (2*Real.pi),NeckHalfAngle) :=
  ⟨halfCircleFold,halfCircleFold_lipschitz.continuous⟩

def halfCircleSourceExtensionCLM (α : ℝ≥0) : Source NeckHalfAngle α →L[ℝ] Source (AddCircle (2*Real.pi)) α :=
  nonexpandingSourcePullbackCLM α halfAngleFoldMap halfCircleFold_lipschitz

theorem halfCircleSourceExtensionCLM_values (α : ℝ≥0) (q : Source NeckHalfAngle α) (θ : AddCircle (2*Real.pi)) :
    values (halfCircleSourceExtensionCLM α q) θ = values q (halfCircleFold θ) := rfl

theorem halfCircleSourceExtensionCLM_on_interval (α : ℝ≥0) (q : Source NeckHalfAngle α) (x : NeckHalfAngle) :
    values (halfCircleSourceExtensionCLM α q) (x.val : AddCircle (2*Real.pi)) = values q x := by
  rw [halfCircleSourceExtensionCLM_values,halfCircleFold_on_interval]

theorem halfCircleSourceRestriction_extension (α : ℝ≥0) (q : Source NeckHalfAngle α) :
    halfCircleSourceRestrictionCLM α (halfCircleSourceExtensionCLM α q) = q := by
  apply source_ext
  intro x
  exact halfCircleSourceExtensionCLM_on_interval α q x

theorem halfCircleSourceExtension_reflection (α : ℝ≥0) (q : Source NeckHalfAngle α) (θ : AddCircle (2*Real.pi)) :
    values (halfCircleSourceExtensionCLM α q) ((Real.pi : AddCircle (2*Real.pi))-θ) =
      values (halfCircleSourceExtensionCLM α q) θ := by
  simp only [halfCircleSourceExtensionCLM_values,halfCircleFold_reflection]

theorem norm_halfCircleSourceExtension_apply_le (α : ℝ≥0) (q : Source NeckHalfAngle α) :
    ‖halfCircleSourceExtensionCLM α q‖ ≤ ‖q‖ :=
  norm_nonexpandingSourcePullback_le halfAngleFoldMap halfCircleFold_lipschitz q


end Steklov.Realization.Analytic.Neck
