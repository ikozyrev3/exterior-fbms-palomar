module

public import SteklovLean.CompactOneSidedCollar
public import SteklovLean.SelectedBoundaryCircleRims

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePhysicalBoundaryCaps
end SteklovLean.FinitePhysicalBoundaryCaps
namespace SteklovLean.PhysicalBoundaryCapPushout
end SteklovLean.PhysicalBoundaryCapPushout
namespace SteklovLean.RegularEndGraph
end SteklovLean.RegularEndGraph

@[expose] public section

/-! # A continuous two-sided seam map into the actual finite cap pushout -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace SteklovLean.PhysicalCapSeamMap
open CompactOneSidedCollar PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open SelectedBoundaryCircleRims RegularEndGraph
abbrev Plane := ℝ × ℝ


variable {B M : Type} [TopologicalSpace B] [LocallyPathConnectedSpace B]
  [TopologicalSpace M] {L : ℕ}
  (index : ConnectedComponents B ≃ Fin L) (T : ConnectedComponents B → ℝ)
  (hT : ∀ d, 0 < T d)
  (H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d))
  (R : Fin L → ℝ) (hR : ∀ l, 0 < R l)
  (i : C(B,M)) {F : B × OldTime → M} {r ε : ℝ}

end SteklovLean.PhysicalCapSeamMap


