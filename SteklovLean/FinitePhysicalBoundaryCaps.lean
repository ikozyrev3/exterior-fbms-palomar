module

public import SteklovLean.PhysicalBoundaryCapPushout

@[expose] public section

/-!
# One topological attachment for finitely many physical boundary circles

The cap piece is a genuine finite disjoint union of closed Cartesian disks.
Its rim is the matching disjoint union of Euclidean circles. A supplied
homeomorphism from the selected physical boundary to this rim specifies the
seam map; the resulting carrier is the actual topological pushout. Deriving
that homeomorphism and proving a smooth global manifold/metric remain open.
-/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped Manifold
open Topology

namespace SteklovLean.FinitePhysicalBoundaryCaps

open PhysicalBoundaryCapPushout

variable {L : ℕ} (R : Fin L → ℝ)

abbrev CapFamily := Σ l : Fin L, ClosedCap (R l)
abbrev RimFamily := Σ l : Fin L, CapRim (R l)


/-- Each rim point enters the corresponding closed cap disk. -/
def rimFamilyToCaps : C(RimFamily R, CapFamily R) where
  toFun p := ⟨p.1, rimToCap (R p.1) p.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro l
    exact continuous_sigmaMk.comp (rimToCap (R l)).continuous


end SteklovLean.FinitePhysicalBoundaryCaps


