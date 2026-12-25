module

public import SteklovLean.Realization.Finite.SourceGraphOuterCoverage

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite
open CompactComplementEnds SourceEndNeighborhoods
variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Finite J]
  {X : M → ExteriorAmbient}

/-- Every actual native source end belongs to a finite geometric regular-tail
cover. The compact set and strict tails are explicit; no end enumeration is assumed. -/
theorem sourceEnds_surjective_of_finite_regular_tail_cover
    (G : J → RegularGraphEndPresentation X) (hX : Continuous X)
    (A : J → ℝ) (hA : ∀ j, (G j).radius < A j) (K : Set M) (hK : IsCompact K)
    (hcover : K ∪ ⋃ j, (G j).tail (A j) = univ) :
    Function.Surjective (fun j ↦ (G j).sourceEnd hX) := by
  intro e
  let C : J → Set M := fun j ↦ (G j).closedCollar (A j) (A j)
  have hC : ∀ j, IsCompact (C j) := fun j ↦ (G j).closedCollar_isCompact (hA j) (A j)
  let L : Compacta M := ⟨K ∪ ⋃ j, C j,hK.union (isCompact_iUnion hC)⟩
  obtain ⟨x,hx⟩ := neighborhood_nonempty e L
  have hxL : x ∉ L.1 := neighborhood_subset_compl e L hx
  have hxK : x ∉ K := fun h ↦ hxL (Or.inl h)
  have hxcover : x ∈ K ∪ ⋃ j, (G j).tail (A j) := by rw [hcover]; exact mem_univ x
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hxcover.resolve_left hxK)
  have hc : IsClopen (Subtype.val ⁻¹' (G j).tail (A j) : Set (L.1ᶜ : Set M)) := by
    let f : (L.1ᶜ : Set M) → ((C j)ᶜ : Set M) := fun q ↦
      ⟨q.1,fun h ↦ q.2 (Or.inr (mem_iUnion.mpr ⟨j,h⟩))⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    exact ((G j).tail_clopen_off_circle hX (hA j)).preimage hf
  have hsub : neighborhood e L ⊆ (G j).tail (A j) := by
    obtain ⟨p,hp,hpx⟩ := hx
    have hpj : p ∈ (Subtype.val ⁻¹' (G j).tail (A j) : Set (L.1ᶜ : Set M)) := by
      change p.1 ∈ (G j).tail (A j)
      rwa [hpx]
    rintro y ⟨q,hq,rfl⟩
    exact hc.connectedComponent_subset hpj (ConnectedComponents.coe_eq_coe'.mp (hq.trans hp.symm))
  exact ⟨j,(G j).sourceEnd_eq_of_outerEndChart hX e ⟨A j,hA j,L,hsub⟩⟩


/-- Distinct geometric ends give an exact enumeration of ALL actual source
ends, not merely an injection of the selected labels into the end type. -/
def sourceEndsEquiv_of_finite_regular_tail_cover
    (G : J → RegularGraphEndPresentation X) (hX : Continuous X)
    (hends : Function.Injective (fun j ↦ (G j).sourceEnd hX))
    (A : J → ℝ) (hA : ∀ j, (G j).radius < A j) (K : Set M) (hK : IsCompact K)
    (hcover : K ∪ ⋃ j, (G j).tail (A j) = univ) : J ≃ SourceEnd M :=
  Equiv.ofBijective (fun j ↦ (G j).sourceEnd hX)
    ⟨hends,sourceEnds_surjective_of_finite_regular_tail_cover G hX A hA K hK hcover⟩


open FinitePunctureValueGluing


end SteklovLean.Realization.Finite


