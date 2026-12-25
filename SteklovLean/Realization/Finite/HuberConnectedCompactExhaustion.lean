module

public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.Connected.LocallyPathConnected

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CompactComplementEnds
end SteklovLean.CompactComplementEnds

@[expose] public section

/-! A connected, locally path-connected source admits a cofinal exhaustion by
connected compacta whenever it has one by compacta with finitely many
components. This is topological preparation for a connected-core
Gauss--Bonnet estimate; it does not assert smoothness of the new frontier or
preserve geodesic-curvature estimates on the original frontier. -/

noncomputable section
open Set Topology

namespace SteklovLean.Realization.Finite.HuberConnectedCompactExhaustion

universe u
variable {X : Type u} [TopologicalSpace X]


open CompactComplementEnds


/-- A homeomorphism induces the corresponding equivalence on connected
components. -/
noncomputable def connectedComponentsEquivOfHomeomorph
    {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv := by
    intro C
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    simp
  right_inv := by
    intro C
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    simp


end SteklovLean.Realization.Finite.HuberConnectedCompactExhaustion


