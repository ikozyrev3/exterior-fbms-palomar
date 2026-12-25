module

public import SteklovLean.Realization.Finite.ArticleRibbonAssembly
public import SteklovLean.Realization.Finite.ArticleStackingFilledSheets
public import SteklovLean.Realization.Finite.ArticleStackingRimCount
public import SteklovLean.Realization.Finite.ArticleStackingSource

@[expose] public section

/-! Rank of a surface of stacked sheets in space, joined by strips, after filling
its ends and capping its boundary circles. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace SteklovLean.Realization.Finite.BridgeScale
open DistinctRibbon FinitePunctureTopology FinitePunctureValueGluing FinitePunctureOpenCharts

/-- Sheets `sh 1, …, sh (m+2)` in space joined by strips `F i j`, with the boundary data
on the unit sphere. -/
structure StackedSurface (m : ℕ) {n : ℕ → ℕ} (M : Set ExteriorAmbient)
    (sh : ℕ → Set ExteriorAmbient)
    (F : (i : ℕ) → Fin (stackingHeightSourceCount n i) → coreRectangle → ExteriorAmbient)
    (R : ℕ → Set Real.Angle) (g : ℕ → Real.Angle → ExteriorAmbient)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → Bool → Set ExteriorAmbient) : Prop where
  sheet_sub : ∀ k ∈ Finset.Icc 1 (m+2), sh k ⊆ M
  strip_sub : ∀ i, 0 < i → i < m+2 → ∀ j, range (F i j) ⊆ M
  cont : ∀ i, 0 < i → i < m+2 → ∀ j, Continuous (F i j) ∧ Function.Injective (F i j)
  disj : ∀ i, 0 < i → i < m+2 → ∀ i', 0 < i' → i' < m+2 → ∀ j j',
    (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount n i)) ≠ ⟨i',j'⟩ →
      Disjoint (range (F i j)) (range (F i' j'))
  ends : ∀ i, 0 < i → i < m+2 → ∀ j, ∀ k ∈ Finset.Icc 1 (m+2), ∀ t, F i j t ∈ sh k ↔
    (k = i ∧ t.1 = 0) ∨ (k = i+1 ∧ t.1 = 1)
  slice : ∀ i, 0 < i → i < m+2 → ∀ j, range (F i j) ∩ {X | ‖X‖ = 1} = ⋃ side, E i j side
  rim : ∀ k ∈ Finset.Icc 1 (m+2), sh k ∩ {X | ‖X‖ = 1} = g k '' R k
  boundary : M ∩ {X | ‖X‖ = 1} = (⋃ k : Finset.Icc 1 (m+2), g k '' R k) ∪
    ⋃ i : Finset.Ioo 0 (m+2), ⋃ j, ⋃ side, E i j side
  filled : filledSheetFamily M (fun k : Fin (m+2) => sh (k.val+1))
    (fun x : stackBridges (stackingHeightSourceCount n) (m+2) => range (F x.1 x.2))

theorem capDisk_patch {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N] {b : ℕ}
    {D : Set N} (A : BoundaryCircleParametrization N b D) (i : Fin b) :
    IsClosed (range (finiteCapDisk A i)) ∧ sheetPatch ↥(range (finiteCapDisk A i)) := by
  let _ := finiteCap_hausdorff A
  have emb : IsClosedEmbedding (finiteCapDisk A i) := by
    have cont : Continuous (finiteCapDisk A i) :=
      (finiteCapDisks_continuous A).comp (continuous_const.prodMk continuous_id)
    apply cont.isClosedEmbedding
    intro x y e
    exact congrArg Prod.snd (finiteCapDisks_injective A
      (show finiteCapDisk A i x = finiteCapDisk A i y from e) (a₁ := (i,x)) (a₂ := (i,y)))
  have hp : sheetPatch BoundaryCapDisk :=
    ⟨(convex_closedBall _ _).contractibleSpace ⟨0,Metric.mem_closedBall_self zero_le_one⟩,
      (convex_closedBall _ _).locallyPathConnectedSpace⟩
  exact ⟨emb.isClosed_range,sheetPatch.homeomorph emb.isEmbedding.toHomeomorph hp⟩

theorem StackedSurface.rank {m : ℕ} (hm : 1 ≤ m) {n : ℕ → ℕ} {M : Set ExteriorAmbient}
    {sh : ℕ → Set ExteriorAmbient}
    {F : (i : ℕ) → Fin (stackingHeightSourceCount n i) → coreRectangle → ExteriorAmbient}
    {R : ℕ → Set Real.Angle} {g : ℕ → Real.Angle → ExteriorAmbient}
    {E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → Bool → Set ExteriorAmbient}
    (T : StackedSurface m M sh F R g E)
    {a : (i : ℕ) → Fin (stackingHeightSourceCount n i) → Real.Angle}
    {σ δ : Bool → (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ} {η d : ℝ}
    (H : stackRimData (m+2) (stackingHeightSourceCount n) a R σ δ η d g E)
    (place : stackingLiftedDistinctGapPlacement (N := n 0) (M := n 1 + 1) (a 1) (a 2))
    {γ b : ℕ} [NeZero b] (h₁ : n 0+1 = γ+b) (h₂ : n 1+1 = γ+1)
    (one : ∀ i, 2 ≤ i → i < m+1 → n i = 0) (caps : sheetCaps M (Fin (m+2)) b) :
    markedCapRank {x : ↥M | ‖x.val‖ = 1} (2*γ) := by
  classical
  obtain ⟨p,r',hr,ht,dis,cN,tN,conn,op,dense,atlas,_⟩ := caps
  let _ := fillingTopology p (fun _ => r')
  let N := Filling (M := ↥M) (J := Fin (m+2))
  let k : ↥M → N := ofOriginal
  have hp : punctureCharts k := filling_punctureCharts p _ (fun _ => hr) ht dis
  have hk : IsEmbedding k := op.isEmbedding
  obtain ⟨e,o,C',cut,hcount,disjB,disjC,arcB,arcC,inc,rims,corner,total⟩ :=
    H.cycles (by omega) h₁ h₂ (fun i hi hi' => one i hi (by omega)) place
  let s := face o (Tuple.sort o)
  let B' := fun x : Fin (n 0 + 1 + (n 1 + 1)) × Bool =>
    (Sum.elim (fun i => E 1 (e i)) (E 2) : Fin (n 0 + 1) ⊕ Fin (n 1 + 1) → Bool →
      Set ExteriorAmbient) (finSumFinEquiv.symm x.1) x.2
  have bij := face_bijective o (Tuple.sort o) (Nat.succ_pos (n 0)) (Nat.succ_pos (n 1))
  have incl (dd f X) (h1 : X ∈ C' dd) (h2 : X ∈ B' (physicalSideLabels f)) :
      f = dd ∨ f = s dd := by
    rcases (inc dd).subset ⟨h1,mem_iUnion.mpr ⟨_,h2⟩⟩ with h|h
    · left
      by_contra hne
      exact disjoint_left.mp (disjB (physicalSideLabels.injective.ne hne)) h2 (h ▸ (arcB dd).right)
    · right
      by_contra hne
      exact disjoint_left.mp (disjB (physicalSideLabels.injective.ne hne)) h2 (h ▸ (arcB (s dd)).left)
  obtain ⟨τ,P,dP,circ,uP,memP⟩ := joined_circle_family s bij.injective
    (fun d => B' (physicalSideLabels d)) C' _ _ arcB arcC
    (fun dd f hne => disjB (physicalSideLabels.injective.ne hne)) disjC
    (fun dd f X h1 h2 => (inc dd).subset ⟨h1,mem_iUnion.mpr ⟨_,h2⟩⟩) hcount
  rw [physicalSideLabels.surjective.iUnion_comp B'] at uP
  have bdry : M ∩ {X | ‖X‖ = 1} = (⋃ x, B' x) ∪ ⋃ d, C' d := T.boundary.trans total
  obtain ⟨A,ν,eA⟩ := loops_parametrize hk P (bdry.trans uP.symm) dP circ
  rw [markedCapRank_iff _ hk dense hp A]
  let Y := FiniteBoundaryCap A
  let _ : CompactSpace Y := finiteCap_compact A
  let _ : T2Space Y := finiteCap_hausdorff A
  let _ : ConnectedSpace Y := finiteCap_connectedSpace A
  obtain ⟨ch⟩ := finiteCap_plane_atlas A atlas
  let _ := ch
  let _ : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace (ℝ × ℝ) Y
  let _ : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let f := finiteCapOriginal A
  have hf : IsClosedEmbedding f := finiteCapOriginal_isClosedEmbedding A
  let w : ↥M → Y := f ∘ k
  have hw : IsEmbedding w := hf.isEmbedding.comp hk
  have fin : firstRationalRank Y < Cardinal.aleph0 := finiteCap_rim_rank A atlas
  obtain ⟨fpatch,fdisj,fcov,fmem⟩ := T.filled N k hk hp dense
  obtain ⟨z0⟩ : Nonempty Y := inferInstance
  let φ : ExteriorAmbient → Y := fun X => if h : X ∈ M then w ⟨X,h⟩ else z0
  have hφ {X} (h : X ∈ M) : φ X = w ⟨X,h⟩ := dite_eq_left h
  have φinj {X X'} (h : X ∈ M) (h' : X' ∈ M) (eq : φ X = φ X') : X = X' := by
    rw [hφ h,hφ h'] at eq
    exact congrArg Subtype.val (hw.injective eq)
  let L : ℕ → Set Y := fun i => f '' closure (k '' {x | x.val ∈ sh (i+1)})
  let G : (i : ℕ) → Fin (stackingHeightSourceCount n i) → coreRectangle → Y :=
    fun i j t => φ (F i j t)
  have memL (i) (hi : i < m+2) {X} (hX : X ∈ M) : φ X ∈ L i ↔ X ∈ sh (i+1) := by
    rw [hφ hX]
    exact (hf.injective.mem_set_image).trans (fmem ⟨i,hi⟩ ⟨X,hX⟩)
  have FM (i) (h0 : 0 < i) (hi : i < m+2) (j t) : F i j t ∈ M :=
    T.strip_sub i h0 hi j (mem_range_self t)
  have memG (i) (h0 : 0 < i) (hi : i < m+2) (j) {X} (hX : X ∈ M) :
      φ X ∈ range (G i j) ↔ X ∈ range (F i j) := by
    constructor
    · rintro ⟨t,h⟩
      exact ⟨t,φinj (FM i h0 hi j t) hX h⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t,rfl⟩
  have S : SheetStrips m (stackingHeightSourceCount n) L G := {
    closed := fun i hi => hf.isClosedMap _ isClosed_closure
    patch := fun i hi => sheetPatch.image hf.isEmbedding (fpatch ⟨i,hi⟩)
    LL := fun i hi j hj hne => (disjoint_image_iff hf.injective).mpr
      (fdisj (i := ⟨i,hi⟩) (j := ⟨j,hj⟩) fun h => hne (congrArg Fin.val h))
    cont := fun i h0 hi j => by
      have eq : G i j = w ∘ fun t => ⟨F i j t,FM i h0 hi j t⟩ := funext fun t => hφ _
      rw [eq]
      exact ⟨hw.continuous.comp ((T.cont i h0 hi j).1.subtype_mk _),hw.injective.comp
        fun x y h => (T.cont i h0 hi j).2 (congrArg Subtype.val h)⟩
    GG := fun i h0 hi i' h0' hi' j j' hne => by
      rw [disjoint_left]
      rintro _ ⟨t,rfl⟩ h
      exact disjoint_left.mp (T.disj i h0 hi i' h0' hi' j j' hne) (mem_range_self t)
        ((memG i' h0' hi' j' (FM i h0 hi j t)).mp h)
    ends := fun i h0 hi j l hl t => by
      change φ (F i j t) ∈ L l ↔ _
      rw [memL l hl (FM i h0 hi j t),T.ends i h0 hi j (l+1)
        (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) t,Nat.add_right_cancel_iff] }
  -- the edge sets lie on the low strips
  have lowmem (y) {X} (hX : X ∈ M) (h1 : ‖X‖ = 1) :
      φ X ∈ range (lowStrips e G y) ↔ ∃ side, X ∈ B' (y,side) := by
    obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
    rcases y with i|j
    · simp only [lowStrips,B',Equiv.symm_apply_apply,Sum.elim_inl]
      rw [memG 1 (by omega) (by omega) (e i) hX,← mem_iUnion,← T.slice 1 (by omega) (by omega) (e i)]
      exact ⟨fun h => ⟨h,h1⟩,fun h => h.1⟩
    · simp only [lowStrips,B',Equiv.symm_apply_apply,Sum.elim_inr]
      rw [memG 2 (by omega) (by omega) j hX,← mem_iUnion,← T.slice 2 (by omega) (by omega) j]
      exact ⟨fun h => ⟨h,h1⟩,fun h => h.1⟩
  have subB (x) : B' x ⊆ M ∩ {X | ‖X‖ = 1} := by
    rw [bdry]
    exact (subset_iUnion B' x).trans subset_union_left
  have subC (dd) : C' dd ⊆ M ∩ {X | ‖X‖ = 1} := by
    rw [bdry]
    exact (subset_iUnion C' dd).trans subset_union_right
  have memW {Q : Set ExteriorAmbient} (hQ : Q ⊆ M) {x : Y} :
      x ∈ toFilling w Q ↔ ∃ X ∈ Q, φ X = x := by
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact ⟨X.val,hX,hφ X.property⟩
    · rintro ⟨X,hX,rfl⟩
      exact ⟨⟨X,hQ hX⟩,hX,(hφ _).symm⟩
  have subB' (x) : B' x ⊆ M := fun X h => (subB x h).1
  have subC' (x) : C' x ⊆ M := fun X h => (subC x h).1
  have closedW {Q : Set ExteriorAmbient} (hQ : Q ⊆ M) (hc : IsCompact Q) :
      IsClosed (toFilling w Q) := by
    have : CompactSpace ↥Q := isCompact_iff_compactSpace.mp hc
    have := (toFilling_homeomorph hw hQ).some.compactSpace
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have arcPath {Q : Set ExteriorAmbient} {x y} (h : simpleArc Q x y) : IsPathConnected Q := by
    obtain ⟨q,_,rfl⟩ := h
    let _ : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by simp⟩)
    exact isPathConnected_range q.continuous
  have disjW {Q Q' : Set ExteriorAmbient} (hQ : Q ⊆ M) (hQ' : Q' ⊆ M) (h : Disjoint Q Q') :
      Disjoint (toFilling w Q) (toFilling w Q') := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨X,hX,rfl⟩ := (memW hQ).mp hx
    obtain ⟨X',hX',eq⟩ := (memW hQ').mp hy
    exact disjoint_left.mp h hX (φinj (hQ' hX') (hQ hX) eq ▸ hX')
  let Ed := fun dd => toFilling w (B' (physicalSideLabels dd))
  let Ar := fun dd => toFilling w (C' dd)
  let K : Cycles o (Tuple.sort o) → Set Y := fun q => range (finiteCapDisk A (ν (τ.symm q)))
  have PM (z) : P z ⊆ M := fun X h => by
    have : X ∈ M ∩ {X | ‖X‖ = 1} := by
      rw [bdry,← uP]
      exact mem_iUnion.mpr ⟨z,h⟩
    exact this.1
  have capP (q) {x : Y} (hx : x ∈ range f) : x ∈ K q ↔ ∃ X ∈ P (τ.symm q), φ X = x := by
    have h : K q ∩ range f = f '' toFilling k (P (τ.symm q)) := by
      rw [← eA (τ.symm q)]
      exact capDisk_cross_range A _
    constructor
    · intro h'
      obtain ⟨_,⟨X,hX,rfl⟩,rfl⟩ := h.subset ⟨h',hx⟩
      exact ⟨X.val,hX,hφ X.property⟩
    · rintro ⟨X,hX,rfl⟩
      have : φ X ∈ f '' toFilling k (P (τ.symm q)) :=
        ⟨k ⟨X,PM _ hX⟩,⟨⟨X,PM _ hX⟩,hX,rfl⟩,(hφ _).symm⟩
      exact (h.symm.subset this).1
  have inK (dd X) (h : X ∈ B' (physicalSideLabels dd) ∪ C' dd) :
      φ X ∈ K (Quotient.mk _ dd) := by
    have hX : X ∈ P (τ.symm (Quotient.mk _ dd)) :=
      (memP _ X).mpr ⟨dd,by rw [Equiv.apply_symm_apply],h⟩
    exact (capP _ ⟨k ⟨X,PM _ hX⟩,(hφ _).symm⟩).mpr ⟨X,hX,rfl⟩
  have rangeφ {X} (hX : X ∈ M) : φ X ∈ range f := ⟨k ⟨X,hX⟩,(hφ _).symm⟩
  have cutC (x up) : ∃ dd, cut x up ∈ C' dd := by
    obtain ⟨dd,rfl⟩ := physicalSideLabels.surjective x
    by_cases h : up = dartRev dd
    · obtain ⟨c,rfl⟩ := bij.surjective dd
      exact ⟨c,h ▸ (arcC c).right⟩
    · refine ⟨dd,?_⟩
      have : up = !dartRev dd := by cases up <;> cases hh : dartRev dd <;> simp_all
      exact this ▸ (arcC dd).left
  have lowrange (y) : range (lowStrips e G y) ⊆ range f := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨i,j,h0,_,hi,eq,_⟩ := S.low hm e y
    rw [eq]
    exact rangeφ (FM i h0 hi j t)
  have uprange (v) : threePieces m L G v ⊆ range f := by
    intro x hx
    rcases mem_threePieces.mp hx with ⟨l,_,_,⟨z,_,rfl⟩,_⟩|⟨_,i,h0,hi,j,t,rfl⟩
    · exact mem_range_self z
    · exact rangeφ (FM i (by omega) hi j t)
  have KC : CycleCaps o (Tuple.sort o) e m L G K Ed Ar := {
    closed := fun q => (capDisk_patch A _).1
    patch := fun q => (capDisk_patch A _).2
    disj := by
      intro q r ne
      apply disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
      have h := finiteCapDisks_injective A (a₁ := (ν (τ.symm r),y)) (a₂ := (ν (τ.symm q),x)) eq
      exact ne (τ.symm.injective (ν.injective (congrArg Prod.fst h))).symm
    edge := fun dd => ⟨closedW (subB' _) (arcB dd).isCompact,
      toFilling_path hw (subB' _) (arcPath (arcB dd)),fun x hx => by
        obtain ⟨X,hX,rfl⟩ := (memW (subB' _)).mp hx
        exact ⟨(lowmem _ (subB' _ hX) (subB _ hX).2).mpr ⟨_,hX⟩,inK dd X (Or.inl hX)⟩⟩
    rim := fun dd => ⟨closedW (subC' _) (arcC dd).isCompact,
      toFilling_path hw (subC' _) (arcPath (arcC dd)),fun x hx => by
        obtain ⟨X,hX,rfl⟩ := (memW (subC' _)).mp hx
        refine ⟨?_,inK dd X (Or.inr hX)⟩
        have hs := (dartSheet dd).isLt
        have sheet (l) (hl : l ∈ Finset.Icc 1 (m+2)) (h : X ∈ g l '' R l) : φ X ∈ L (l-1) := by
          have hl' := Finset.mem_Icc.mp hl
          rw [memL _ (by omega) (subC' _ hX),Nat.sub_add_cancel hl'.1]
          exact ((T.rim l hl).symm.subset h).1
        rw [mem_threePieces]
        rcases rims dd hX with h|⟨h2,⟨i,h3,h4,j,side,h⟩|⟨l,h3,h4,h⟩⟩
        · exact Or.inl ⟨(dartSheet dd).val,by omega,Or.inl rfl,
            sheet _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h,fun _ => rfl⟩
        · refine Or.inr ⟨h2,i,h3,h4,j,(memG i (by omega) h4 j (subC' _ hX)).mpr ?_⟩
          exact ((T.slice i (by omega) h4 j).symm.subset (mem_iUnion.mpr ⟨side,h⟩)).1
        · exact Or.inl ⟨l-1,by omega,Or.inr ⟨h2,by omega⟩,
            sheet l (Finset.mem_Icc.mpr ⟨by omega,h4⟩) h,fun h' => (h' h2).elim⟩⟩
    Ed_disj := fun dd f' hne => disjW (subB' _) (subB' _)
      (disjB (physicalSideLabels.injective.ne hne))
    A_disj := fun dd f' hne => disjW (subC' _) (subC' _) (disjC hne)
    turn := fun dd => ⟨⟨_,(memW (subB' _)).mpr ⟨_,(arcB dd).right,rfl⟩,
        (memW (subC' _)).mpr ⟨_,(arcC dd).left,rfl⟩⟩,
      ⟨_,(memW (subC' _)).mpr ⟨_,(arcC dd).right,rfl⟩,
        (memW (subB' _)).mpr ⟨_,(arcB (s dd)).left,rfl⟩⟩⟩
    meet := by
      intro dd d' x h1 h2
      obtain ⟨X,hX,rfl⟩ := (memW (subC' _)).mp h1
      obtain ⟨X',hX',eq⟩ := (memW (subB' _)).mp h2
      have := φinj (subB' _ hX') (subC' _ hX) eq
      exact incl dd d' X hX (this ▸ hX')
    bound := by
      intro q x hq hx
      have hr : x ∈ range f := by
        rcases hx with ⟨v,h⟩|⟨y,h⟩
        · exact uprange v h
        · exact lowrange y h
      obtain ⟨X,hX,rfl⟩ := (capP q hr).mp hq
      obtain ⟨dd,h1,h2⟩ := (memP _ X).mp hX
      refine ⟨dd,h1.trans (Equiv.apply_symm_apply τ q),?_⟩
      rcases h2 with h2|h2
      · exact Or.inl ((memW (subB' _)).mpr ⟨X,h2,rfl⟩)
      · exact Or.inr ((memW (subC' _)).mpr ⟨X,h2,rfl⟩)
    corner := by
      intro dd v x h1 h2
      obtain ⟨X,hX,rfl⟩ := (memW (subB' _)).mp h1
      obtain ⟨t,hE⟩ := (lowmem _ (subB' _ hX) (subB _ hX).2).mpr ⟨_,hX⟩
      have key : ∃ up, φ X ∈ L (ribbonEnds (physicalSideLabels dd).1 up).val := by
        obtain ⟨i,j,h0,h3,hi,eq,st⟩ := S.low hm e (physicalSideLabels dd).1
        have s0 : (ribbonEnds (physicalSideLabels dd).1 false).val + 1 = i := by simpa using st false
        have s1 : (ribbonEnds (physicalSideLabels dd).1 true).val + 1 = i+1 := by simpa using st true
        rw [← hE] at h2 ⊢
        rcases (S.low_ends hm e _ v t).mp h2 with ⟨_,h⟩|⟨_,h⟩
        · refine ⟨false,?_⟩
          have h' := (S.ends i h0 hi j _ (by omega) t).mpr (Or.inl ⟨s0,h⟩)
          exact (congrFun eq t).symm ▸ h'
        · refine ⟨true,?_⟩
          have h' := (S.ends i h0 hi j (ribbonEnds (physicalSideLabels dd).1 true).val
            (by omega) t).mpr (Or.inr ⟨by omega,h⟩)
          exact (congrFun eq t).symm ▸ h'
      obtain ⟨up,hL⟩ := key
      let l := ribbonEnds (physicalSideLabels dd).1 up
      have hl : l.val < 3 := l.isLt
      have hs := (memL l.val (by omega) (subB' _ hX)).mp hL
      obtain ⟨θ,hθ,eq⟩ := (T.rim (l.val+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).subset
        ⟨hs,(subB _ hX).2⟩
      obtain ⟨up',h⟩ := corner (physicalSideLabels dd) l θ hθ (eq.symm ▸ hX)
      obtain ⟨d',h'⟩ := cutC (physicalSideLabels dd) up'
      exact ⟨d',(memW (subC' _)).mpr ⟨X,(h.symm.trans eq) ▸ h',rfl⟩⟩
    strip := by
      intro dd y x h1 h2
      obtain ⟨X,hX,rfl⟩ := (memW (subC' _)).mp h1
      obtain ⟨side,h⟩ := (lowmem y (subC' _ hX) (subC _ hX).2).mp h2
      obtain ⟨d',h'⟩ := physicalSideLabels.surjective (y,side)
      exact ⟨d',(memW (subB' _)).mpr ⟨X,h' ▸ h,rfl⟩⟩
    all := by
      intro x
      rcases finiteCap_cover A x with ⟨y,rfl⟩|⟨⟨j,z⟩,rfl⟩
      · have hy : y ∈ (⋃ i : Fin (m+2), closure (k '' {x | x.val ∈ sh (i.val+1)})) ∪
            ⋃ x : stackBridges (stackingHeightSourceCount n) (m+2),
              k '' {z | z.val ∈ range (F x.1 x.2)} := fcov.symm ▸ mem_univ y
        rcases hy with hy|hy
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
          left
          by_cases h : i.val < 2
          · exact ⟨⟨i.val,by omega⟩,mem_threePieces.mpr (Or.inl ⟨i.val,i.isLt,Or.inl rfl,
              ⟨y,hi,rfl⟩,fun _ => rfl⟩)⟩
          · exact ⟨2,mem_threePieces.mpr (Or.inl ⟨i.val,i.isLt,Or.inr ⟨rfl,by omega⟩,
              ⟨y,hi,rfl⟩,fun h' => (h' rfl).elim⟩)⟩
        · obtain ⟨⟨⟨i,hi⟩,j⟩,X,hX,rfl⟩ := mem_iUnion.mp hy
          obtain ⟨h0,hi'⟩ := Finset.mem_Ioo.mp hi
          have hG : f (k X) ∈ range (G i j) := by
            have := (memG i h0 hi' j X.property).mpr hX
            rwa [hφ X.property] at this
          by_cases h3 : 3 ≤ i
          · exact Or.inl ⟨2,mem_threePieces.mpr (Or.inr ⟨rfl,i,h3,hi',j,hG⟩)⟩
          · right; left
            obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
            · refine ⟨finSumFinEquiv (.inl (e.symm j)),?_⟩
              simp only [lowStrips,Equiv.symm_apply_apply,Sum.elim_inl,Equiv.apply_symm_apply]
              exact hG
            · refine ⟨finSumFinEquiv (.inr j),?_⟩
              simp only [lowStrips,Equiv.symm_apply_apply,Sum.elim_inr]
              exact hG
      · right; right
        refine ⟨τ (ν.symm j),z,?_⟩
        rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply] }
  exact S.rank hm (fun i hi hi' => by
    have := one (i-1) (by omega) (by omega)
    change n (i-1)+1 = 1
    omega) KC fin h₁ h₂

end SteklovLean.Realization.Finite.BridgeScale
