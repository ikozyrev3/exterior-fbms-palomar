module

public import SteklovLean.Realization.Finite.ArticleMixedSides
public import SteklovLean.Realization.Finite.ArticleSeparateClosures
public import SteklovLean.Realization.Finite.ArticleSourceAttachment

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

variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ} {A : FiniteDoublingData c U V}
variable {N : Type} [TopologicalSpace N] [T2Space N]

def bandInUnion (A : FiniteDoublingData c U V) (τ d : ℝ) (F : V → RectMap)
    (j : V) (p : coreRectangle) : ↥(retainedSheets A τ d ∪ ⋃ l, range (F l)) :=
  ⟨F j p,Or.inr (mem_iUnion.mpr ⟨j,mem_range_self _⟩)⟩

omit [T2Space N] in
theorem bandInUnion_contact (a : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (hv : IsClosedEmbedding (verticalFamily A τ d))
    {F : V → RectMap}
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (att : realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
      (fun p : Σ _ : V, ↥coreAngles => startEdge (F p.1) p.2)
      (fun p : Σ _ : V, ↥coreAngles => endEdge (F p.1) p.2)
      (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F))
    {k : ↥(retainedSheets A τ d ∪ ⋃ l, range (F l)) → N} (hk : IsEmbedding k)
    (j : V) (p : coreRectangle) (i : Fin 2) :
    k (bandInUnion A τ d F j p) ∈ closure (range
      (k ∘ sheetInUnion A τ d (⋃ l, range (F l)) i)) ↔
      p.1 = (if i = 0 then 0 else 1) := by
  let S := sheetInUnion A τ d (⋃ l, range (F l)) i
  have emb : IsClosedEmbedding S := IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (hv.comp (IsClosedEmbedding.sigmaMk (σ := fun l => ↥(verticalSheets A τ d l)) (i := i)))
  rw [range_comp,← mem_preimage,← hk.closure_eq_preimage_closure_image,emb.isClosed_range.closure_eq]
  rcases p with ⟨t,z⟩
  constructor
  · rintro ⟨x,hx⟩
    have eq : verticalFamily A τ d ⟨i,x⟩ = F j (t,z) := congrArg Subtype.val hx
    have mem : F j (t,z) ∈ retainedSheets A τ d :=
      (verticalFamily_range A τ d).subset ⟨⟨i,x⟩,eq⟩
    rcases att.edge_only (t,⟨j,z⟩) mem with e|e
    · obtain rfl : t = 0 := Subtype.ext e
      have h : (⟨i,x⟩ : Σ l, ↥(verticalSheets A τ d l)) = a.sourceEdge ht hs 0 ⟨j,z⟩ :=
        hv.injective (eq.trans (congrFun (ha j).1 z))
      simp [show i = 0 from congrArg Sigma.fst h]
    obtain rfl : t = 1 := Subtype.ext e
    have h : (⟨i,x⟩ : Σ l, ↥(verticalSheets A τ d l)) = a.sourceEdge ht hs 1 ⟨j,z⟩ :=
      hv.injective (eq.trans (congrFun (ha j).2 z))
    simp [show i = 1 from congrArg Sigma.fst h]
  intro e
  change t = _ at e
  subst t
  fin_cases i
  · exact ⟨(a.sourceEdge ht hs 0 ⟨j,z⟩).2,Subtype.ext (congrFun (ha j).1 z).symm⟩
  exact ⟨(a.sourceEdge ht hs 1 ⟨j,z⟩).2,Subtype.ext (congrFun (ha j).2 z).symm⟩

def filledBands (A : FiniteDoublingData c U V) (τ d : ℝ) (F : V → RectMap) :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (k : ↥(retainedSheets A τ d ∪ ⋃ l, range (F l)) → Y), IsEmbedding k →
    punctureCharts k → DenseRange k →
    let L := fun i => closure (range (k ∘ sheetInUnion A τ d (⋃ l, range (F l)) i))
    let B := fun j => k ∘ bandInUnion A τ d F j
    (∀ i, sheetPatch ↥(L i)) ∧ Disjoint (L 0) (L 1) ∧
    L 0 ∪ L 1 ∪ ⋃ j, range (B j) = univ ∧
    (∀ j, IsClosedEmbedding (B j)) ∧
    (Pairwise fun j l => Disjoint (range (B j)) (range (B l))) ∧
    ∀ j p i, B j p ∈ L i ↔ p.1 = (if i = 0 then 0 else 1)

theorem filledBands_of_attachment (a : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (hv : IsClosedEmbedding (verticalFamily A τ d))
    {F : V → RectMap}
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (att : realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
      (fun p : Σ _ : V, ↥coreAngles => startEdge (F p.1) p.2)
      (fun p : Σ _ : V, ↥coreAngles => endEdge (F p.1) p.2)
      (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F))
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F))
    (cov : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (k : ↥(retainedSheets A τ d ∪ ⋃ l, range (F l)) → Y), IsEmbedding k →
    punctureCharts k → DenseRange k →
    let L := fun i => closure (range (k ∘ sheetInUnion A τ d (⋃ l, range (F l)) i))
    (∀ i, sheetPatch ↥(L i)) ∧ Disjoint (L 0) (L 1) ∧
    L 0 ∪ L 1 ∪ k '' {x | x.val ∈ ⋃ j, range (F j)} = univ) : filledBands A τ d F := by
  let g (j : V) (p : coreRectangle) : Icc (0:ℝ) 1 × (Σ _ : V, ↥coreAngles) :=
    (p.1,⟨j,p.2⟩)
  have cont (j) : Continuous (F j) :=
    he.continuous.comp (show Continuous (g j) from
      continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd))
  intro Y _ _ _ k hk hq hden L G
  obtain ⟨ct,dis,cover⟩ := cov Y k hk hq hden
  refine ⟨ct,dis,?_,?_,?_,bandInUnion_contact a ht hs hv ha att hk⟩
  · have eq : ⋃ j, range (G j) = k '' {x | x.val ∈ ⋃ j, range (F j)} := by
      ext y
      constructor
      · intro hy
        obtain ⟨j,p,rfl⟩ := mem_iUnion.mp hy
        exact ⟨bandInUnion A τ d F j p,mem_iUnion.mpr ⟨j,p,rfl⟩,rfl⟩
      rintro ⟨x,hx,rfl⟩
      obtain ⟨j,p,ep⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j,p,congrArg k (Subtype.ext ep)⟩
    rw [eq]
    exact cover
  · intro j
    have co : Continuous (G j) := hk.continuous.comp ((cont j).subtype_mk _)
    apply co.isClosedEmbedding
    intro p q e
    have eq : g j p = g j q := he.injective (congrArg Subtype.val (hk.injective e))
    exact congrArg (fun w : Icc (0:ℝ) 1 × (Σ _ : V, ↥coreAngles) => (w.1,w.2.2)) eq
  intro j l ne
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,e⟩
  have eq : g l q = g j p := he.injective (congrArg Subtype.val (hk.injective e))
  exact ne (congrArg (fun w => w.2.1) eq.symm)

open ForceBallField CompactComplementEnds
set_option maxHeartbeats 1600000

omit [Fintype V] in
theorem band_compact (F : V → RectMap)
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F)) :
    ∀ j, IsCompact (range (F j)) := by
  intro j
  let g (p : coreRectangle) : Icc (0:ℝ) 1 × (Σ _ : V, ↥coreAngles) := (p.1,⟨j,p.2⟩)
  have hg : Continuous g := continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
  exact isCompact_range (he.continuous.comp hg)


end SteklovLean.Realization.Finite.BridgeScale
