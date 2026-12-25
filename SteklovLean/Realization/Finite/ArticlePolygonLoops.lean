module

public import SteklovLean.Realization.Finite.ArticleBridgeAssembly
public import SteklovLean.Realization.Finite.ArticleCollarExclusion
public import SteklovLean.Realization.Finite.ArticlePolygonRimImage

@[expose] public section

/-! Joining actual rim gaps and rectangle sides on the sphere. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds
variable {b : ℕ} [NeZero b] {τ d r : ℝ}

def rimChain (h : collarAtlas (genusZeroNativeData b d) τ d r) (i : Fin 2)
    (R : ZMod b → Set ExteriorAmbient) :=
  rimMap (genusZeroNativeData b d) τ d i '' parameterRim (genusZeroNativeData b d) τ d i =
    ⋃ j, R j ∧
  (∀ j, IsCompact (R j) ∧ IsPathConnected (R j) ∧
    h.arc i j (sideAngle true) ∈ R j ∧ h.arc i (j+1) (sideAngle false) ∈ R j) ∧
  Pairwise fun j k => Disjoint (R j) (R k)

theorem orderedRim.chain_with {P : (ZMod b → Set ExteriorAmbient) → Prop} {h : collarAtlas (genusZeroNativeData b d) τ d r} {i : Fin 2}
    (ho : orderedRim h i)
    (hc : ContinuousOn (rimMap (genusZeroNativeData b d) τ d i)
      (parameterRim (genusZeroNativeData b d) τ d i))
    (hi : InjOn (rimMap (genusZeroNativeData b d) τ d i)
      (parameterRim (genusZeroNativeData b d) τ d i))
    (extra : ∀ s t, smallPolygonCuts s t →
      parameterRim (genusZeroNativeData b d) τ d i = ⋃ j, polygonGap s t j →
      P (fun j => rimMap (genusZeroNativeData b d) τ d i '' polygonGap s t j)) :
    ∃ R, rimChain h i R ∧ P R := by
  obtain ⟨s,t,hs,e,H⟩ := ho
  obtain ⟨hg,hd⟩ := hs.geometry
  let f := rimMap (genusZeroNativeData b d) τ d i
  have sub (j) : polygonGap s t j ⊆ parameterRim (genusZeroNativeData b d) τ d i := by
    rw [e]
    exact subset_iUnion _ j
  refine ⟨fun j => f '' polygonGap s t j,⟨by rw [e,image_iUnion],?_,?_⟩,extra s t hs e⟩
  · intro j
    have hl : t j ≤ polygonStep b + s (j+1) := by linarith [(hs j).2.2.2,(hs (j+1)).1]
    refine ⟨(hg j).1.image_of_continuousOn (hc.mono (sub j)),
      (hg j).2.image' (hc.mono (sub j)),?_,?_⟩
    · refine ⟨_,mem_image_of_mem (polygonRay j) (left_mem_Icc.mpr hl),?_⟩
      unfold collarAtlas.arc collarAtlas.sheet
      rw [(H j).1]
      rfl
    · refine ⟨_,mem_image_of_mem (polygonRay j) (right_mem_Icc.mpr hl),?_⟩
      unfold collarAtlas.arc collarAtlas.sheet
      rw [(H j).2]
      rfl
  intro j k hjk
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  obtain rfl := hi (sub k hy) (sub j hx) eq
  exact disjoint_left.mp (hd hjk) hx hy


def polygonLoop (F : ZMod b → RectMap) (R S : ZMod b → Set ExteriorAmbient) (j : ZMod b) :=
  R j ∪ range (rectangleSide (F j) true) ∪ S j ∪ range (rectangleSide (F (j+1)) false)

theorem polygonLoop_geometry {h : collarAtlas (genusZeroNativeData b d) τ d r}
    {R S : ZMod b → Set ExteriorAmbient} (hR : rimChain h 0 R) (hS : rimChain h 1 S)
    {F : ZMod b → RectMap}
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F))
    (ha : ∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j) (j : ZMod b) :
    IsCompact (polygonLoop F R S j) ∧ IsPathConnected (polygonLoop F R S j) := by
  have hc (k : ZMod b) (a : Bool) : Continuous (rectangleSide (F k) a) := by
    let g : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 × (Σ _ : ZMod b, ↥coreAngles) :=
      fun t => (t,⟨k,sideAngle a⟩)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    exact he.continuous.comp hg
  let _ : PathConnectedSpace (Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by simp⟩)
  obtain ⟨kr,pr,ar,br⟩ := hR.2.1 j
  obtain ⟨ks,ps,as',_⟩ := hS.2.1 j
  rw [← (ha j).1] at ar
  rw [← (ha j).2] at as'
  rw [← (ha (j+1)).1] at br
  refine ⟨((kr.union (isCompact_range (hc j true))).union ks).union
    (isCompact_range (hc (j+1) false)),?_⟩
  have hp := pr.union (isPathConnected_range (hc j true)) ⟨_,ar,⟨⟨0,by simp⟩,rfl⟩⟩
  have hq := hp.union ps ⟨_,Or.inr ⟨⟨1,by simp⟩,rfl⟩,as'⟩
  exact hq.union (isPathConnected_range (hc (j+1) false))
    ⟨_,Or.inl (Or.inl br),⟨⟨0,by simp⟩,rfl⟩⟩

theorem polygonLoop_slice {h : collarAtlas (genusZeroNativeData b d) τ d r}
    {R S : ZMod b → Set ExteriorAmbient} (hR : rimChain h 0 R) (hS : rimChain h 1 S)
    {F : ZMod b → RectMap} (hx : ∀ j, rectangleExterior (F j))
    (hs : retainedSheets (genusZeroNativeData b d) τ d ∩ {X | ‖X‖ = 1} =
      ⋃ i, rimMap (genusZeroNativeData b d) τ d i '' parameterRim (genusZeroNativeData b d) τ d i) :
    (retainedSheets (genusZeroNativeData b d) τ d ∪ ⋃ j, range (F j)) ∩ {X | ‖X‖ = 1} =
      ⋃ j, polygonLoop F R S j := by
  have two (g : Fin 2 → Set ExteriorAmbient) : (⋃ i, g i) = g 0 ∪ g 1 := by
    ext X
    simp [Fin.exists_fin_two]
  rw [union_inter_distrib_right,hs,two,hR.1,hS.1,iUnion_inter]
  ext X
  simp only [mem_union,mem_iUnion,fun j => (hx j).slice,polygonLoop]
  constructor
  · rintro ((⟨j,hj⟩|⟨j,hj⟩)|⟨j,a,hj⟩)
    · exact ⟨j,Or.inl (Or.inl (Or.inl hj))⟩
    · exact ⟨j,Or.inl (Or.inr hj)⟩
    cases a
    · exact ⟨j-1,Or.inr (by simpa using hj)⟩
    · exact ⟨j,Or.inl (Or.inl (Or.inr hj))⟩
  rintro ⟨j,((hj|hj)|hj)|hj⟩
  · exact Or.inl (Or.inl ⟨j,hj⟩)
  · exact Or.inr ⟨j,true,hj⟩
  · exact Or.inl (Or.inr ⟨j,hj⟩)
  · exact Or.inr ⟨j+1,false,hj⟩


end SteklovLean.Realization.Finite.BridgeScale
