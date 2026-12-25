module

public import SteklovLean.CompactComplementEnds

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.SourceEndNeighborhoods
open CompactComplementEnds
variable {M : Type*} [TopologicalSpace M]

theorem neighborhood_nonempty (e : SourceEnd M) (K : Compacta M) :
    (neighborhood e K).Nonempty := by
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe (e.component K)
  exact ⟨q.1, q, hq, rfl⟩

theorem neighborhood_subset_compl (e : SourceEnd M) (K : Compacta M) :
    neighborhood e K ⊆ K.1ᶜ := by
  rintro x ⟨q, _, rfl⟩
  exact q.2

/-- A connected source region avoiding K and meeting the selected end
component is entirely in that component. No local connectedness is needed. -/
theorem preconnected_subset_neighborhood (e : SourceEnd M) (K : Compacta M)
    {A : Set M} (hA : IsPreconnected A) (hdis : Disjoint A K.1)
    (hmeet : (A ∩ neighborhood e K).Nonempty) : A ⊆ neighborhood e K := by
  let B : Set (K.1ᶜ : Set M) := Subtype.val ⁻¹' A
  have himage : Subtype.val '' B = A := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, fun hxK ↦ Set.disjoint_left.mp hdis hx hxK⟩, hx, rfl⟩
  have hB : IsPreconnected B := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact hA
  obtain ⟨x, hxA, hx⟩ := hmeet
  obtain ⟨p, hp, rfl⟩ := hx
  intro q hq
  let q' : (K.1ᶜ : Set M) := ⟨q, fun hqK ↦ Set.disjoint_left.mp hdis hq hqK⟩
  have hmem : q' ∈ connectedComponent p := hB.subset_connectedComponent hxA hq
  exact ⟨q', (ConnectedComponents.coe_eq_coe'.mpr hmem).trans hp, rfl⟩

end SteklovLean.SourceEndNeighborhoods


