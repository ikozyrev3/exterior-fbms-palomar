module

public import SteklovLean.Realization.Finite.ArticleSourceOpen

@[expose] public section

/-! The relative interior in the original half cylinder and its open image. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

theorem verticalSheets_compl (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) :
    (verticalSheets A τ d i)ᶜ = ⋃ k, removedRegion A τ d i k := by
  ext q
  constructor
  · intro hn
    by_cases h : ∃ k, centreDistance (seamPole A k) q < 16*Real.sqrt τ
    · obtain ⟨k,hk⟩ := h
      exact mem_iUnion.mpr ⟨k,hk,hn⟩
    push Not at h
    exact False.elim (hn ⟨fun k => le_trans (by linarith [Real.sqrt_nonneg τ]) (h k),
      mem_iInter.mpr fun k => Or.inl (h k)⟩)
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  exact hk.2

theorem collarAtlas.edge_not_interior (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (i : Fin 2) (p : Σ _ : V, ↥coreAngles) :
    (h.sourceEdge ht hs i p).2.val ∉ interior (verticalSheets A τ d i) := by
  have hr := Real.sqrt_pos.mpr ht
  have hm : collarRay (Real.sqrt τ) p.2 ∈ collarArc (Real.sqrt τ) := by
    rw [← collarRay_range hr]
    exact mem_range_self _
  have ha := (h.arc_frontier ht hs i p.1 hm).1
  have hc := closure_mono (show removedRegion A τ d i (.inr p.1) ⊆
    (verticalSheets A τ d i)ᶜ from fun _ hx => hx.2) ha
  rw [closure_compl] at hc
  exact hc

theorem collarAtlas.off_edges {B : FiniteDoublingData c (Fin 0) V}
    (h : collarAtlas B τ d r) (ht : 0 < τ) (hs : separateShells B τ)
    {s : ℝ} (he : exactHalfFrontier B τ d s)
    (x : Σ i, ↥(verticalSheets B τ d i)) :
    x ∉ range (h.sourceEdge ht hs 0) ∪ range (h.sourceEdge ht hs 1) ↔
    x.2.val ∈ interior (verticalSheets B τ d x.1) := by
  constructor
  · rintro hn
    by_contra hx
    have hc : x.2.val ∈ closure (verticalSheets B τ d x.1)ᶜ := by
      rw [closure_compl]
      exact hx
    rw [verticalSheets_compl,closure_iUnion_of_finite] at hc
    obtain ⟨k,hk⟩ := mem_iUnion.mp hc
    rcases k with k|j
    · exact Fin.elim0 k
    have hf : x.2.val ∈ frontier (removedRegion B τ d x.1 (.inr j)) :=
      ⟨hk,fun hu => (interior_subset hu).2 x.2.property⟩
    obtain ⟨a,H⟩ := he
    rw [← (H x.1 j).1,← collarRay_range (Real.sqrt_pos.mpr ht),← range_comp] at hf
    obtain ⟨φ,e⟩ := hf
    have hy := collarRay_mem (Real.sqrt_pos.mpr ht) φ
    obtain ⟨hp,_,ep⟩ := h.source_spec x.1 j hy
    obtain ⟨hq,_,eq⟩ := a.source_spec x.1 j hy
    have eu : h.source x.1 j (collarRay (Real.sqrt τ) φ) = x.2.val := by
      rcases le_total r s with hrs|hsr
      · exact (a.1.injOn _ _ ⟨hp.1,hp.2.trans_le hrs⟩ hq (ep.trans eq.symm)).trans e
      exact (h.1.injOn _ _ hp ⟨hq.1,hq.2.trans_le hsr⟩ (ep.trans eq.symm)).trans e
    have ex : h.sourceEdge ht hs x.1 ⟨j,φ⟩ = x := by
      rcases x with ⟨i,q⟩
      exact congrArg (fun z => Sigma.mk i z) (Subtype.ext eu)
    apply hn
    rcases (show x.1 = 0 ∨ x.1 = 1 by omega) with h0|h1
    · exact Or.inl ⟨⟨j,φ⟩,by rwa [← h0]⟩
    exact Or.inr ⟨⟨j,φ⟩,by rwa [← h1]⟩
  intro hx hn
  rcases hn with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact h.edge_not_interior ht hs 0 p hx
  exact h.edge_not_interior ht hs 1 p hx

def innerSheet (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2)
    (q : ↥(interior (verticalSheets A τ d i))) : Σ k, ↥(verticalSheets A τ d k) :=
  ⟨i,⟨q.val,interior_subset q.property⟩⟩

theorem collarAtlas.inner_open (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (i : Fin 2) :
    IsOpenEmbedding (fun q : ↥(interior (verticalSheets A τ d i)) =>
      (Quot.mk _ (.inl (innerSheet A τ d i q)) : h.sourceAssembly ht hs)) := by
  have hi : IsOpenEmbedding (innerSheet A τ d i) :=
    (IsOpenEmbedding.sigmaMk (σ := fun k => ↥(verticalSheets A τ d k)) (i := i)).comp
      (IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val))
  have hn (k : Fin 2) (p : Σ _ : V, ↥coreAngles) :
      h.sourceEdge ht hs k p ∉ range (innerSheet A τ d i) := by
    rintro ⟨q,eq⟩
    have e : i = k := congrArg Sigma.fst eq
    subst k
    have eq' : q.val = (h.sourceEdge ht hs i p).2.val :=
      congrArg (fun x : Σ k, ↥(verticalSheets A τ d k) => x.2.val) eq
    exact h.edge_not_interior ht hs i p (eq' ▸ q.property)
  apply open_quot_map (sourceSeam (h.sourceEdge ht hs 0) (h.sourceEdge ht hs 1))
    (IsOpenEmbedding.inl.comp hi)
  intro x y he
  cases he with
  | left p => exact ⟨fun ⟨q,e⟩ => hn 0 p ⟨q,Sum.inl.inj e⟩,by simp⟩
  | right p => exact ⟨fun ⟨q,e⟩ => hn 1 p ⟨q,Sum.inl.inj e⟩,by simp⟩

end SteklovLean.Realization.Finite.BridgeScale
