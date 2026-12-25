module

public import SteklovLean.Realization.Analytic.NeckAngularReflection
public import SteklovLean.Realization.Analytic.NeckHalfCircleFold

@[expose] public section

/-! Exact norm-preserving even extension of actual Holder sources from the half cylinder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

abbrev HalfAngularCylinder (S : ℝ) := Icc (-S) S × NeckHalfAngle
abbrev HalfAngularSource (S : ℝ) (α : ℝ≥0) := Source (HalfAngularCylinder S) α

def halfNeckInclusion (S : ℝ) : C(HalfAngularCylinder S,AngularCylinder S) :=
  ⟨fun p => (p.1,(p.2.val : AddCircle (2*Real.pi))),
    by fun_prop⟩

theorem halfNeckInclusion_isometry (S : ℝ) : Isometry (halfNeckInclusion S) := by
  apply Isometry.of_dist_eq
  intro p q
  change max (dist p.1 q.1) (dist (p.2.val : AddCircle (2*Real.pi)) (q.2.val : AddCircle (2*Real.pi))) = _
  rw [halfCircleInterval_isometry.dist_eq]
  rfl

def halfNeckFold (S : ℝ) : C(AngularCylinder S,HalfAngularCylinder S) :=
  ⟨fun p => (p.1,halfCircleFold p.2),continuous_fst.prodMk (halfCircleFold_lipschitz.continuous.comp continuous_snd)⟩

theorem halfNeckFold_lipschitz (S : ℝ) : LipschitzWith 1 (halfNeckFold S) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change max (dist p.1 q.1) (dist (halfCircleFold p.2) (halfCircleFold q.2)) ≤ (1 : ℝ≥0)*dist p q
  simpa only [NNReal.coe_one,one_mul] using! max_le_max le_rfl (halfCircleFold_lipschitz.dist_le_mul p.2 q.2)

theorem halfNeckFold_inclusion (S : ℝ) (p : HalfAngularCylinder S) :
    halfNeckFold S (halfNeckInclusion S p) = p := by
  apply Prod.ext
  · rfl
  · exact halfCircleFold_on_interval p.2

theorem halfNeckFold_reflection (S : ℝ) (p : AngularCylinder S) :
    halfNeckFold S (neckAngularReflectionPoint S p) = halfNeckFold S p := by
  apply Prod.ext
  · rfl
  · exact halfCircleFold_reflection p.2

def halfNeckSourceExtensionCLM (S : ℝ) (α : ℝ≥0) : HalfAngularSource S α →L[ℝ] AngularSource S α :=
  nonexpandingSourcePullbackCLM α (halfNeckFold S) (halfNeckFold_lipschitz S)

def halfNeckSourceRestrictionCLM (S : ℝ) (α : ℝ≥0) : AngularSource S α →L[ℝ] HalfAngularSource S α :=
  nonexpandingSourcePullbackCLM α (halfNeckInclusion S) (halfNeckInclusion_isometry S).lipschitzWith

theorem halfNeckSourceExtensionCLM_values (S : ℝ) (α : ℝ≥0) (q : HalfAngularSource S α) (p : AngularCylinder S) :
    values (halfNeckSourceExtensionCLM S α q) p = values q (halfNeckFold S p) := rfl

theorem halfNeckSourceRestrictionCLM_values (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) (p : HalfAngularCylinder S) :
    values (halfNeckSourceRestrictionCLM S α q) p = values q (halfNeckInclusion S p) := rfl

theorem halfNeckSourceRestriction_extension (S : ℝ) (α : ℝ≥0) (q : HalfAngularSource S α) :
    halfNeckSourceRestrictionCLM S α (halfNeckSourceExtensionCLM S α q) = q := by
  apply source_ext
  intro p
  simp only [halfNeckSourceRestrictionCLM_values,halfNeckSourceExtensionCLM_values,halfNeckFold_inclusion]


theorem norm_halfNeckSourceExtension_apply_le (S : ℝ) (α : ℝ≥0) (q : HalfAngularSource S α) :
    ‖halfNeckSourceExtensionCLM S α q‖ ≤ ‖q‖ :=
  norm_nonexpandingSourcePullback_le (halfNeckFold S) (halfNeckFold_lipschitz S) q

theorem norm_halfNeckSourceRestriction_apply_le (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) :
    ‖halfNeckSourceRestrictionCLM S α q‖ ≤ ‖q‖ :=
  norm_nonexpandingSourcePullback_le (halfNeckInclusion S) (halfNeckInclusion_isometry S).lipschitzWith q

theorem norm_halfNeckSourceExtension_apply (S : ℝ) (α : ℝ≥0) (q : HalfAngularSource S α) :
    ‖halfNeckSourceExtensionCLM S α q‖ = ‖q‖ := by
  apply le_antisymm (norm_halfNeckSourceExtension_apply_le S α q)
  have h := norm_halfNeckSourceRestriction_apply_le S α (halfNeckSourceExtensionCLM S α q)
  simpa only [halfNeckSourceRestriction_extension] using h

end Steklov.Realization.Analytic.Neck
