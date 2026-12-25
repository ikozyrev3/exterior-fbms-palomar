module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import SteklovLean.Realization.Analytic.NeckC2AngularReflection
public import SteklovLean.Realization.Analytic.NeckC2HeightTrace
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface

@[expose] public section

/-! Genuine half C2 Neumann height traces of actual invariant cylinder jets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

def neckAngularInvariantJetSubmodule {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    Submodule ℝ (NeckC2HolderJet hS α) :=
  (neckC2AngularReflectionCLM hS α-ContinuousLinearMap.id ℝ _).ker

theorem mem_neckAngularInvariantJetSubmodule_iff {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (U : NeckC2HolderJet hS α) :
    U ∈ neckAngularInvariantJetSubmodule hS α ↔ neckC2AngularReflectionCLM hS α U = U := by
  change neckC2AngularReflectionCLM hS α U-U = 0 ↔ _
  exact sub_eq_zero

def neckHalfC2HeightTraceCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S) :
    neckAngularInvariantJetSubmodule hS α →L[ℝ] HalfNeumannC2Jet α :=
  (((halfCircleC2RestrictionCLM α).comp (neckC2HeightTraceCLM hS α t)).domRestrict
    (neckAngularInvariantJetSubmodule hS α)).codRestrict (halfNeumannC2Submodule α) (fun U => by
      apply halfCircleC2Restriction_mem_neumann
      intro right
      have hR := (mem_neckAngularInvariantJetSubmodule_iff hS α U.val).mp U.property
      have h := angularInvariantJet_side_angular_value_zero hS U.val hR t right
      cases right <;> exact h)


theorem norm_neckHalfC2HeightTraceCLM_apply_le {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S)
    (U : neckAngularInvariantJetSubmodule hS α) : ‖neckHalfC2HeightTraceCLM hS α t U‖ ≤ ‖U‖ :=
  (norm_halfCircleC2RestrictionCLM_apply_le α _).trans (norm_neckC2HeightTraceCLM_apply_le hS α t U.val)


end Steklov.Realization.Analytic.Neck
