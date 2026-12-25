module

public import SteklovLean.Realization.Finite.ArticleCappedCylinders
public import SteklovLean.Realization.Finite.ArticleClosurePeriods
public import SteklovLean.Realization.Finite.ArticlePolygonCapRank

@[expose] public section

/-! The closed pieces in a finite puncture filling of a mixed assembly. -/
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
  {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
  {N : Type} [TopologicalSpace N] {k : ↥(mixedSurface A τ d G F) → N}

def patchInMixed (A : FiniteDoublingData c U V) (τ d : ℝ)
    (G : U → fullCylinder → ExteriorAmbient) (F : V → RectMap) (j : U ⊕ V)
    (p : Icc (0:ℝ) 1 × bridgeAngles j) : ↥(mixedSurface A τ d G F) :=
  ⟨mixedBridge G F j p,.inr (mem_iUnion.mpr ⟨j,p,rfl⟩)⟩

theorem mixedAttachment.patch_embeddings (hm : mixedAttachment A τ d G F)
    (hk : IsEmbedding k) [T2Space N] :
    let M := fun j => k ∘ patchInMixed A τ d G F j
    (∀ j, IsClosedEmbedding (M j)) ∧ Pairwise fun j l => Disjoint (range (M j)) (range (M l)) := by
  intro M
  let g (j : U ⊕ V) : Icc (0:ℝ) 1 × bridgeAngles j → Icc (0:ℝ) 1 × (Σ i : U ⊕ V, bridgeAngles i) :=
    fun p => (p.1,⟨j,p.2⟩)
  have eq {j l} (p q) (e : M j p = M l q) : g j p = g l q :=
    hm.1.injective (congrArg Subtype.val (hk.injective e))
  constructor
  · intro j
    have hg : Continuous (g j) := continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
    have cont : Continuous (M j) := hk.continuous.comp ((hm.1.continuous.comp hg).subtype_mk _)
    apply cont.isClosedEmbedding
    intro p q e
    have h := eq p q e
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (eq_of_heq (Sigma.mk.inj h₂).2)
  intro j l ne
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,e⟩
  exact ne (congrArg (fun x => x.2.1) (eq p q e.symm))

theorem mixedAttachment.patch_contact (hm : mixedAttachment A τ d G F)
    (hk : IsEmbedding k) (hv : IsClosedEmbedding (verticalFamily A τ d))
    (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (j : U ⊕ V) (p : Icc (0:ℝ) 1 × bridgeAngles j) (i : Fin 2) :
    k (patchInMixed A τ d G F j p) ∈ closure (range (k ∘ sheetInUnion A τ d
      (⋃ l, range (mixedBridge G F l)) i)) ↔ p.1 = (if i = 0 then 0 else 1) := by
  let S := sheetInUnion A τ d (⋃ l, range (mixedBridge G F l)) i
  have emb : IsClosedEmbedding S := IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (hv.comp (IsClosedEmbedding.sigmaMk (σ := fun l => ↥(verticalSheets A τ d l)) (i := i)))
  rw [range_comp,← mem_preimage,← hk.closure_eq_preimage_closure_image,emb.isClosed_range.closure_eq]
  let M := bridgeFamilyMap (mixedBridge G F)
  have hl (p) : verticalFamily A τ d (mixedEdge h a hc hc1 ht hs 0 p) = startEdge M p := by
    rcases p with ⟨j|j,φ⟩
    · exact (h.sourceEdge_eq hc hc1 ht 0 j φ).trans (congrFun (hg j).2.1 φ).symm
    exact (congrFun (hf j).1 φ).symm
  have hr (p) : verticalFamily A τ d (mixedEdge h a hc hc1 ht hs 1 p) = endEdge M p := by
    rcases p with ⟨j|j,φ⟩
    · exact (h.sourceEdge_eq hc hc1 ht 1 j φ).trans (congrFun (hg j).2.2.1 φ).symm
    exact (congrFun (hf j).2 φ).symm
  have fst (l) (q) : (mixedEdge h a hc hc1 ht hs l q).1 = l := by
    rcases q with ⟨j|j,z⟩ <;> rfl
  rcases p with ⟨t,z⟩
  let q : Σ j : U ⊕ V, bridgeAngles j := ⟨j,z⟩
  constructor
  · rintro ⟨x,hx⟩
    have eq : verticalFamily A τ d ⟨i,x⟩ = M (t,q) := congrArg Subtype.val hx
    have mem : M (t,q) ∈ retainedSheets A τ d :=
      (verticalFamily_range A τ d).subset ⟨⟨i,x⟩,eq⟩
    rcases hm.2.edge_only (t,q) mem with e|e
    · obtain rfl : t = 0 := Subtype.ext e
      have hi := hv.injective (eq.trans (hl q).symm)
      simp [show i = 0 from (congrArg Sigma.fst hi).trans (fst _ _)]
    obtain rfl : t = 1 := Subtype.ext e
    have hi := hv.injective (eq.trans (hr q).symm)
    simp [show i = 1 from (congrArg Sigma.fst hi).trans (fst _ _)]
  have lift (l : Fin 2) : ∃ x : verticalSheets A τ d l,
      verticalFamily A τ d ⟨l,x⟩ = verticalFamily A τ d (mixedEdge h a hc hc1 ht hs l q) := by
    generalize em : mixedEdge h a hc hc1 ht hs l q = y
    have e := fst l q
    rw [em] at e
    rcases y with ⟨m,x⟩
    change m = l at e
    subst m
    exact ⟨x,rfl⟩
  intro e
  change t = _ at e
  subst t
  obtain ⟨x,hx⟩ := lift i
  refine ⟨x,Subtype.ext ?_⟩
  fin_cases i
  · exact hx.trans (hl q)
  exact hx.trans (hr q)

theorem cylinder_contact_path {B : fullCylinder → N} (hc : Continuous B)
    {L : Set N} (t : Icc (0:ℝ) 1) (e : ∀ p, B p ∈ L ↔ p.1 = t) :
    IsPathConnected (L ∩ range B) := by
  have eq : L ∩ range B = range (fun z => B (t,z)) := by
    ext y
    constructor
    · rintro ⟨h,⟨⟨s,z⟩,rfl⟩⟩
      obtain rfl : s = t := (e _).mp h
      exact ⟨z,rfl⟩
    rintro ⟨z,rfl⟩
    exact ⟨(e _).mpr rfl,mem_range_self _⟩
  let _ : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := fun x : ℝ => (x : Real.Angle))
      (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩) Real.Angle.continuous_coe
  rw [eq]
  exact isPathConnected_range (hc.comp (continuous_const.prodMk continuous_id))

variable {b : ℕ} [NeZero b] {A' : FiniteDoublingData c U (ZMod b)} {F' : ZMod b → RectMap}

theorem mixedAttachment.pieces [T2Space N] (hm : mixedAttachment A' τ d G F')
    {u : ↥(mixedSurface A' τ d G F') → N}
    (hk : IsEmbedding u) (hp : punctureCharts u) (hd : DenseRange u)
    (hv : IsClosedEmbedding (verticalFamily A' τ d))
    (h : fullGraphs A' τ d) (a : collarAtlas A' τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A' τ)
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F' j) = a.arc 0 j ∧ endEdge (F' j) = a.arc 1 j) :
    let L := fun i => closure (range (u ∘ sheetInUnion A' τ d (⋃ l, range (mixedBridge G F' l)) i))
    mixedPieces (L 0) (L 1) (fun j => range (u ∘ patchInMixed A' τ d G F' (.inr j)))
      (fun i => u ∘ cylinderInMixed A' τ d G F' i) := by
  intro L
  obtain ⟨st,cov,_⟩ := filled_sheet_cover hv (isCompact_iUnion hm.compact_patches) hk hp hd
  obtain ⟨emb,dis⟩ := hm.patch_embeddings hk
  have edge := hm.patch_contact hk hv h a hc hc1 ht hs hg hf
  refine ⟨st,isClosed_closure,isClosed_closure,fun _ _ ne => dis (Sum.inr_injective.ne ne),?_,?_,
    fun _ _ ne => dis (Sum.inl_injective.ne ne),fun i j => dis (show (Sum.inl i : U ⊕ ZMod b) ≠ .inr j by simp),
    fun i => (emb (.inl i)).isEmbedding,?_,?_⟩
  · intro j
    exact ⟨(emb (.inr j)).isClosed_range,
      sheetPatch.homeomorph (emb (.inr j)).isEmbedding.toHomeomorph rectangle_sheetPatch⟩
  · intro j
    exact ⟨rectangle_contact_path (emb (.inr j)).continuous 0 (fun p => edge (.inr j) p 0),
      rectangle_contact_path (emb (.inr j)).continuous 1 (fun p => edge (.inr j) p 1)⟩
  · intro i
    exact ⟨cylinder_contact_path (emb (.inl i)).continuous 0 (fun p => edge (.inl i) p 0),
      cylinder_contact_path (emb (.inl i)).continuous 1 (fun p => edge (.inl i) p 1)⟩
  intro y
  rcases cov.symm.subset (mem_univ y) with (h|h)|⟨x,hx,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨j|j,p,ep⟩ := mem_iUnion.mp hx
  · exact .inr (.inr (.inr ⟨j,p,congrArg u (Subtype.ext ep)⟩))
  exact .inr (.inr (.inl ⟨j,p,congrArg u (Subtype.ext ep)⟩))

end SteklovLean.Realization.Finite.BridgeScale
