module

public import SteklovLean.Realization.Finite.ArticleSheetClosure

@[expose] public section

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


variable {X N : Type} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]

theorem separate_sheet_closures {k : X → N} (hk : IsEmbedding k) (hp : punctureCharts k)
    (S T K : Set X) (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T)
    (hc : IsCompact K) (cov : ∀ x, x ∈ S ∪ T ∨ x ∈ K) :
    Disjoint (closure (k '' S)) (closure (k '' T)) := by
  apply disjoint_left.mpr
  intro y hy hz
  have hn : y ∉ range k := by
    rintro ⟨x,rfl⟩
    exact disjoint_left.mp hd (show x ∈ S by
      rw [← hs.closure_eq,hk.closure_eq_preimage_closure_image]
      exact hy) (show x ∈ T by
      rw [← ht.closure_eq,hk.closure_eq_preimage_closure_image]
      exact hz)
  obtain ⟨e,he,h0⟩ := hp.2 _ hn
  let U := (k '' K ∪ ((range k)ᶜ \ {y}))ᶜ
  have hu : IsOpen U := ((hc.image hk.continuous).isClosed.union hp.1.sdiff.isClosed).isOpen_compl
  have my : y ∈ U := by
    rintro (⟨x,_,h⟩|h)
    · exact hn ⟨x,h⟩
    exact h.2 rfl
  obtain ⟨V,op,mem,sub,_,con,_⟩ := InteriorPunctureNeighborhoods.chart_neighborhood_basis
    e y he h0 U hu my
  have eq : k '' (k ⁻¹' V 0) = V 0 \ {y} := by
    rw [image_preimage_eq_inter_range]
    ext z
    exact ⟨fun h => ⟨h.1,fun hzy => hn (mem_singleton_iff.mp hzy ▸ h.2)⟩,
      fun h => ⟨h.1,Classical.byContradiction fun m => sub 0 h.1 (.inr ⟨m,h.2⟩)⟩⟩
  have pc : IsPreconnected (k ⁻¹' V 0) := hk.isInducing.isPreconnected_image.mp
    (by rw [eq]; exact (con 0).isPreconnected)
  have cover : k ⁻¹' V 0 ⊆ S ∪ T := fun x hx => (cov x).resolve_right
    (fun h => sub 0 hx (.inl ⟨x,h,rfl⟩))
  obtain ⟨_,hv,x,hx,rfl⟩ := mem_closure_iff.mp hy _ (op 0) (mem 0)
  obtain ⟨_,hw,z,hz',rfl⟩ := mem_closure_iff.mp hz _ (op 0) (mem 0)
  obtain ⟨_,_,a,b⟩ := isPreconnected_closed_iff.mp pc S T hs ht cover ⟨x,hv,hx⟩ ⟨z,hw,hz'⟩
  exact disjoint_left.mp hd a b

variable {U V : Type} [Fintype U] [Fintype V] {c τ d : ℝ} {A : FiniteDoublingData c U V}

def sheetInUnion (A : FiniteDoublingData c U V) (τ d : ℝ) (P : Set ExteriorAmbient)
    (i : Fin 2) (x : verticalSheets A τ d i) : ↥(retainedSheets A τ d ∪ P) :=
  ⟨verticalFamily A τ d ⟨i,x⟩,Or.inl ((verticalFamily_range A τ d).subset (mem_range_self _))⟩

theorem filled_sheet_cover (hv : IsClosedEmbedding (verticalFamily A τ d))
    {P : Set ExteriorAmbient} (hc : IsCompact P)
    {k : ↥(retainedSheets A τ d ∪ P) → N} (hk : IsEmbedding k)
    (hp : punctureCharts k) (hd : DenseRange k) :
    let L := fun i => closure (range (k ∘ sheetInUnion A τ d P i))
    let C := k '' {x | x.val ∈ P}
    Disjoint (L 0) (L 1) ∧ L 0 ∪ L 1 ∪ C = univ ∧
    ∀ i, L i ∩ C = k '' (range (sheetInUnion A τ d P i) ∩ {x | x.val ∈ P}) := by
  intro L C
  let S := fun i => range (sheetInUnion A τ d P i)
  let K := {x : ↥(retainedSheets A τ d ∪ P) | x.val ∈ P}
  have hs (i) : IsClosed (S i) := by
    have he : IsClosedEmbedding (sheetInUnion A τ d P i) :=
      IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
        (hv.comp (IsClosedEmbedding.sigmaMk (σ := fun l => ↥(verticalSheets A τ d l)) (i := i)))
    exact he.isClosed_range
  have hdj : Disjoint (S 0) (S 1) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have eq : (⟨1,y⟩ : Σ i, ↥(verticalSheets A τ d i)) = ⟨0,x⟩ :=
      hv.injective (congrArg Subtype.val e)
    exact one_ne_zero (congrArg Sigma.fst eq)
  have hK : IsCompact K := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hc
    (by rw [Subtype.range_val]; exact subset_union_right)
  have cov (x) : x ∈ S 0 ∪ S 1 ∨ x ∈ K := by
    rcases x.property with h|h
    · obtain ⟨⟨i,z⟩,e⟩ := (verticalFamily_range A τ d).symm.subset h
      fin_cases i
      · exact .inl (.inl ⟨z,Subtype.ext e⟩)
      exact .inl (.inr ⟨z,Subtype.ext e⟩)
    exact .inr h
  have eq (i) : L i = closure (k '' S i) := by simp only [L,S,range_comp]
  refine ⟨by rw [eq,eq]; exact separate_sheet_closures hk hp _ _ K (hs _) (hs _) hdj hK cov,?_,?_⟩
  · rw [eq,eq]
    apply eq_univ_of_forall
    have sub : range k ⊆ closure (k '' S 0) ∪ closure (k '' S 1) ∪ C := by
      rintro _ ⟨x,rfl⟩
      rcases cov x with (a|a)|a
      · exact .inl (.inl (subset_closure ⟨x,a,rfl⟩))
      · exact .inl (.inr (subset_closure ⟨x,a,rfl⟩))
      exact .inr ⟨x,a,rfl⟩
    exact fun y => closure_minimal sub ((isClosed_closure.union isClosed_closure).union
      (hK.image hk.continuous).isClosed) (hd y)
  intro i
  rw [eq]
  ext y
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    refine ⟨x,⟨?_,hx⟩,rfl⟩
    change x ∈ S i
    rw [← (hs i).closure_eq,hk.closure_eq_preimage_closure_image]
    exact hy
  rintro ⟨x,⟨hx,hK'⟩,rfl⟩
  exact ⟨subset_closure ⟨x,hx,rfl⟩,x,hK',rfl⟩

open ForceBallField

theorem genusZero_closed_cover (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (P : Set ExteriorAmbient), IsCompact P →
      ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        (k : ↥(retainedSheets A τ d ∪ P) → Y), IsEmbedding k →
        punctureCharts k → DenseRange k →
        let L := fun i => closure (range (k ∘ sheetInUnion A τ d P i))
        let C := k '' {x | x.val ∈ P}
        (∀ i, sheetPatch ↥(L i)) ∧ Disjoint (L 0) (L 1) ∧ L 0 ∪ L 1 ∪ C = univ ∧
        ∀ i, L i ∩ C = k '' (range (sheetInUnion A τ d P i) ∩ {x | x.val ∈ P}) := by
  filter_upwards [genusZero_sheet_closure b,genusZero_vertical_embedding b]
    with d h hv A τ P hc Y _ _ _ k hk hp hd
  exact ⟨h Y _ subset_union_left k hk hp.1,filled_sheet_cover hv hc hk hp hd⟩

end SteklovLean.Realization.Finite.BridgeScale
