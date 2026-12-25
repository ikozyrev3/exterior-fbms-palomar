module

public import SteklovLean.Realization.Finite.ArticleMixedSource
public import SteklovLean.Realization.Finite.ArticleSheetInterior

@[expose] public section

noncomputable section
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}
variable {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
variable (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
variable (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)

theorem mixedEdge_not_interior (i : Fin 2) (p : Σ j : U ⊕ V, bridgeAngles j) :
    (mixedEdge h a hc hc1 ht hs i p).2.val ∉ interior (verticalSheets A τ d i) := by
  rcases p with ⟨j|j,φ⟩
  · have hf : (h.sourceEdge hc hc1 ht i j φ).2.val ∈ frontier (removedRegion A τ d i (.inl j)) := by
      rw [← (h hc hc1 i j).choose_spec.choose_spec.2.2.2.2.1]
      exact ⟨_,mem_range_self φ,rfl⟩
    have H := closure_mono (show removedRegion A τ d i (.inl j) ⊆
      (verticalSheets A τ d i)ᶜ from fun _ hx => hx.2) hf.1
    rw [closure_compl] at H
    exact H
  exact a.edge_not_interior ht hs i ⟨j,φ⟩

theorem mixedEdge_interior {s : ℝ} (he : exactHalfFrontier A τ d s)
    (x : Σ i, ↥(verticalSheets A τ d i))
    (hn : x ∉ range (mixedEdge h a hc hc1 ht hs 0) ∪ range (mixedEdge h a hc hc1 ht hs 1)) :
    x.2.val ∈ interior (verticalSheets A τ d x.1) := by
  have ne (p) : mixedEdge h a hc hc1 ht hs x.1 p ≠ x := by
    intro e
    apply hn
    rcases (show x.1 = 0 ∨ x.1 = 1 by omega) with h0|h1
    · exact Or.inl ⟨p,by rwa [← h0]⟩
    exact Or.inr ⟨p,by rwa [← h1]⟩
  by_contra hx
  have hn' : x.2.val ∈ closure (verticalSheets A τ d x.1)ᶜ := by
    rw [closure_compl]
    exact hx
  rw [verticalSheets_compl,closure_iUnion_of_finite] at hn'
  obtain ⟨k,hk⟩ := mem_iUnion.mp hn'
  have hf : x.2.val ∈ frontier (removedRegion A τ d x.1 k) :=
    ⟨hk,fun hu => (interior_subset hu).2 x.2.property⟩
  rcases k with j|j
  · rw [← (h hc hc1 x.1 j).choose_spec.choose_spec.2.2.2.2.1,← range_comp] at hf
    obtain ⟨φ,e⟩ := hf
    apply ne ⟨.inl j,φ⟩
    rcases x with ⟨i,q⟩
    exact congrArg (fun z => Sigma.mk i z) (Subtype.ext e)
  obtain ⟨b,H⟩ := he
  rw [← (H x.1 j).1,← collarRay_range (Real.sqrt_pos.mpr ht),← range_comp] at hf
  obtain ⟨φ,e⟩ := hf
  have hy := collarRay_mem (Real.sqrt_pos.mpr ht) φ
  obtain ⟨hp,_,ep⟩ := a.source_spec x.1 j hy
  obtain ⟨hq,_,eq⟩ := b.source_spec x.1 j hy
  have eu : a.source x.1 j (collarRay (Real.sqrt τ) φ) = x.2.val := by
    rcases le_total r s with hrs|hsr
    · exact (b.1.injOn _ _ ⟨hp.1,hp.2.trans_le hrs⟩ hq (ep.trans eq.symm)).trans e
    exact (a.1.injOn _ _ hp ⟨hq.1,hq.2.trans_le hsr⟩ (ep.trans eq.symm)).trans e
  apply ne ⟨.inr j,φ⟩
  rcases x with ⟨i,q⟩
  exact congrArg (fun z => Sigma.mk i z) (Subtype.ext eu)

theorem mixedSource_inner_open (i : Fin 2) :
    IsOpenEmbedding (fun q : ↥(interior (verticalSheets A τ d i)) =>
      (Quot.mk _ (.inl (innerSheet A τ d i q)) : mixedSource h a hc hc1 ht hs)) := by
  have hi : IsOpenEmbedding (innerSheet A τ d i) :=
    (IsOpenEmbedding.sigmaMk (σ := fun k => ↥(verticalSheets A τ d k)) (i := i)).comp
      (IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val))
  have hn (k : Fin 2) (p : Σ j : U ⊕ V, bridgeAngles j) :
      mixedEdge h a hc hc1 ht hs k p ∉ range (innerSheet A τ d i) := by
    rintro ⟨q,eq⟩
    have e : i = k := by
      rcases p with ⟨j|j,φ⟩ <;> exact congrArg Sigma.fst eq
    subst k
    have eq' : q.val = (mixedEdge h a hc hc1 ht hs i p).2.val :=
      congrArg (fun x : Σ k, ↥(verticalSheets A τ d k) => x.2.val) eq
    exact mixedEdge_not_interior h a hc hc1 ht hs i p (eq' ▸ q.property)
  apply open_quot_map (sourceSeam (mixedEdge h a hc hc1 ht hs 0) (mixedEdge h a hc hc1 ht hs 1))
    (IsOpenEmbedding.inl.comp hi)
  intro x y he
  cases he with
  | left p => exact ⟨fun ⟨q,e⟩ => hn 0 p ⟨q,Sum.inl.inj e⟩,by simp⟩
  | right p => exact ⟨fun ⟨q,e⟩ => hn 1 p ⟨q,Sum.inl.inj e⟩,by simp⟩

end SteklovLean.Realization.Finite.BridgeScale
