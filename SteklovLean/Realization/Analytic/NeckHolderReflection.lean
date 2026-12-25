module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! # Genuine metric reflection on the finite cylinder and its full Hölder carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_a7ec48df_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckReflectionPoint (S : ℝ) (p : AngularCylinder S) : AngularCylinder S :=
  (⟨-p.1.val, by constructor <;> linarith [p.1.property.1,p.1.property.2]⟩,p.2)

@[simp] theorem neckReflectionPoint_involution (S : ℝ) (p : AngularCylinder S) :
    neckReflectionPoint S (neckReflectionPoint S p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    exact neg_neg _
  · rfl

theorem neckReflectionPoint_isometry (S : ℝ) : Isometry (neckReflectionPoint S) := by
  apply Isometry.of_dist_eq
  intro p q
  change max |(-p.1.val)-(-q.1.val)| (dist p.2 q.2) = max |p.1.val-q.1.val| (dist p.2 q.2)
  rw [neg_sub_neg, abs_sub_comm]

def neckReflectionMap (S : ℝ) : C(AngularCylinder S, AngularCylinder S) :=
  ⟨neckReflectionPoint S, (neckReflectionPoint_isometry S).continuous⟩

def neckReflectionSource (S : ℝ) {α : ℝ≥0} (q : Source (AngularCylinder S) α) : Source (AngularCylinder S) α :=
  ofBounded ((values q).compContinuous (neckReflectionMap S)) ‖q‖ (fun p z => by
    exact (values_holder_bound q (neckReflectionPoint S p) (neckReflectionPoint S z)).trans_eq
      (by rw [(neckReflectionPoint_isometry S).dist_eq]))

@[simp] theorem neckReflectionSource_values (S : ℝ) {α : ℝ≥0} (q : Source (AngularCylinder S) α)
    (p : AngularCylinder S) : values (neckReflectionSource S q) p = values q (neckReflectionPoint S p) := rfl

theorem norm_neckReflectionSource_le (S : ℝ) {α : ℝ≥0} (q : Source (AngularCylinder S) α) :
    ‖neckReflectionSource S q‖ ≤ ‖q‖ := by
  apply (norm_ofBounded_le _ (norm_nonneg q) _).trans
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
    intro p
    exact abs_values_le_norm q (neckReflectionPoint S p)
  · exact le_refl _

def neckReflectionLinear (S : ℝ) (α : ℝ≥0) : Source (AngularCylinder S) α →ₗ[ℝ] Source (AngularCylinder S) α where
  toFun := neckReflectionSource S
  map_add' := by intro q r; apply source_ext; intro p; rfl
  map_smul' := by intro c q; apply source_ext; intro p; rfl

def neckReflectionCLM (S : ℝ) (α : ℝ≥0) : Source (AngularCylinder S) α →L[ℝ] Source (AngularCylinder S) α :=
  (neckReflectionLinear S α).mkContinuous 1 (by
    intro q
    simpa only [one_mul] using! norm_neckReflectionSource_le S q)

@[simp] theorem neckReflectionCLM_values (S : ℝ) (α : ℝ≥0) (q : Source (AngularCylinder S) α)
    (p : AngularCylinder S) : values (neckReflectionCLM S α q) p = values q (neckReflectionPoint S p) := rfl

@[simp] theorem neckReflectionCLM_involution (S : ℝ) (α : ℝ≥0) (q : Source (AngularCylinder S) α) :
    neckReflectionCLM S α (neckReflectionCLM S α q) = q := by
  apply source_ext
  intro p
  simp only [neckReflectionCLM_values, neckReflectionPoint_involution]

theorem norm_neckReflectionCLM_apply (S : ℝ) (α : ℝ≥0) (q : Source (AngularCylinder S) α) :
    ‖neckReflectionCLM S α q‖ = ‖q‖ := by
  apply le_antisymm (norm_neckReflectionSource_le S q)
  have h := norm_neckReflectionSource_le S (neckReflectionCLM S α q)
  simpa only [show neckReflectionSource S (neckReflectionCLM S α q) = q from
    neckReflectionCLM_involution S α q] using! h

end Steklov.Realization.Analytic.Neck
