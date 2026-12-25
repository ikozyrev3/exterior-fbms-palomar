module

public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! Actual norm-contracting constant radial extension to the entire cylinder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

abbrev GlobalAngularCylinder := ℝ × AddCircle (2 * Real.pi)

def neckGlobalProjection {S : ℝ} (hS : 0 ≤ S) (p : GlobalAngularCylinder) : AngularCylinder S :=
  (projIcc (-S) S (by linarith) p.1,p.2)

theorem neckGlobalProjection_lipschitz {S : ℝ} (hS : 0 ≤ S) :
    LipschitzWith 1 (neckGlobalProjection hS) := by
  apply LipschitzWith.of_dist_le_mul
  intro p r
  change max (dist (projIcc (-S) S (by linarith) p.1) (projIcc (-S) S (by linarith) r.1))
    (dist p.2 r.2) ≤ (1 : ℝ≥0) * dist p r
  simp only [NNReal.coe_one,one_mul]
  apply max_le_max _ le_rfl
  simpa only [NNReal.coe_one,one_mul] using
    (LipschitzWith.projIcc (show -S ≤ S by linarith)).dist_le_mul p.1 r.1

def neckGlobalProjectionMap {S : ℝ} (hS : 0 ≤ S) : C(GlobalAngularCylinder,AngularCylinder S) :=
  ⟨neckGlobalProjection hS,(neckGlobalProjection_lipschitz hS).continuous⟩

def neckGlobalSourceExtensionCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    Source (AngularCylinder S) α →L[ℝ] Source GlobalAngularCylinder α :=
  nonexpandingSourcePullbackCLM α (neckGlobalProjectionMap hS) (neckGlobalProjection_lipschitz hS)

@[simp] theorem neckGlobalSourceExtensionCLM_values {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (q : Source (AngularCylinder S) α) (p : GlobalAngularCylinder) :
    values (neckGlobalSourceExtensionCLM hS α q) p = values q (neckGlobalProjection hS p) := rfl

@[simp] theorem neckGlobalSourceExtensionCLM_on_neck {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (q : Source (AngularCylinder S) α) (p : AngularCylinder S) :
    values (neckGlobalSourceExtensionCLM hS α q) (p.1.val,p.2) = values q p := by
  change values q (projIcc (-S) S (by linarith) p.1.val,p.2) = _
  rw [projIcc_of_mem _ p.1.property]

theorem norm_neckGlobalSourceExtensionCLM_apply_le {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (q : Source (AngularCylinder S) α) : ‖neckGlobalSourceExtensionCLM hS α q‖ ≤ ‖q‖ :=
  norm_nonexpandingSourcePullback_le (neckGlobalProjectionMap hS) (neckGlobalProjection_lipschitz hS) q


end Steklov.Realization.Analytic.Neck
