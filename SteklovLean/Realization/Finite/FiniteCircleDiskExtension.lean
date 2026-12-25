module

public import SteklovLean.Realization.Finite.CircleRadialExtension

@[expose] public section

/-! Disk extensions for component permutations and arbitrary circle maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite
variable {b b' : ℕ}

/-- Permuting the boundary components and changing each circle coordinate
extends to a homeomorphism of the literal finite disk families. -/
def finiteCircleDiskExtension (eIndex : Fin b ≃ Fin b')
    (eCircle : Fin b → Circle ≃ₜ Circle) :
    (Fin b × BoundaryCapDisk) ≃ₜ (Fin b' × BoundaryCapDisk) where
  toFun p := (eIndex p.1, circleDiskExtension (eCircle p.1) p.2)
  invFun p := (eIndex.symm p.1, (circleDiskExtension (eCircle (eIndex.symm p.1))).symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (continuous_const : Continuous (fun _ : BoundaryCapDisk => eIndex i)).prodMk
      (circleDiskExtension (eCircle i)).continuous
  continuous_invFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (continuous_const : Continuous (fun _ : BoundaryCapDisk => eIndex.symm i)).prodMk
      (circleDiskExtension (eCircle (eIndex.symm i))).symm.continuous

/-- The induced boundary equivalence uses exactly the given component
permutation and circle homeomorphisms. -/
def finiteCircleParameterEquiv (eIndex : Fin b ≃ Fin b')
    (eCircle : Fin b → Circle ≃ₜ Circle) : (Fin b × Circle) ≃ (Fin b' × Circle) where
  toFun p := (eIndex p.1, eCircle p.1 p.2)
  invFun p := (eIndex.symm p.1, (eCircle (eIndex.symm p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem finiteCircleDiskExtension_boundary (eIndex : Fin b ≃ Fin b')
    (eCircle : Fin b → Circle ≃ₜ Circle) (p : Fin b × Circle) :
    finiteCircleDiskExtension eIndex eCircle (finiteCapBoundary b p) =
      finiteCapBoundary b' (finiteCircleParameterEquiv eIndex eCircle p) := by
  apply Prod.ext
  · rfl
  · exact circleDiskExtension_boundary (eCircle p.1) p.2

variable {N : Type*} [TopologicalSpace N] {D : Set N}
  (A : BoundaryCircleParametrization N b D)
  (A' : BoundaryCircleParametrization N b' D)


end SteklovLean.Realization.Finite


