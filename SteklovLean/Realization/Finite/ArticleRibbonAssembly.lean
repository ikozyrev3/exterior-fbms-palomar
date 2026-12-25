module

public import SteklovLean.Realization.Finite.ArticleRibbonRealize
public import SteklovLean.Realization.Finite.ArticleUpperSheets

@[expose] public section

/-! Rank of a capped surface made of sheets, strips and disks along the cycles of
a three-sheet ribbon. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open DistinctRibbon

section Labels
variable {N K : ℕ}

theorem ribbonEnds_rim (d : SameGapBandDart (N+1) (K+1)) :
    ribbonEnds (physicalSideLabels d).1 (!dartRev d) = dartSheet d := by
  cases d <;> simp [physicalSideLabels,dartRev,dartSheet,ribbonEnds]

theorem ribbonEnds_face (a : Fin (K+1) ↪ Fin (N+1)) (e : Equiv.Perm (Fin (K+1)))
    (d : SameGapBandDart (N+1) (K+1)) :
    ribbonEnds (physicalSideLabels (face a e d)).1 (dartRev (face a e d)) = dartSheet d := by
  cases d with
  | lower i =>
    simp only [face,gapExit]
    split <;> simp [physicalSideLabels,dartRev,dartSheet,ribbonEnds]
  | firstUpper i => simp [face,physicalSideLabels,dartRev,dartSheet,ribbonEnds]
  | secondUpper i => simp [face,physicalSideLabels,dartRev,dartSheet,ribbonEnds]
  | upper i => simp [face,physicalSideLabels,dartRev,dartSheet,ribbonEnds]

end Labels

variable {Y : Type}

/-- The first two sheets, and all later sheets with the strips between them. -/
def threePieces (m : ℕ) {c : ℕ → ℕ} (L : ℕ → Set Y) (G : (i : ℕ) → Fin (c i) → coreRectangle → Y)
    (v : Fin 3) : Set Y :=
  {x | (v ≠ 2 ∧ x ∈ L v.val) ∨ v = 2 ∧ x ∈ (⋃ k ∈ {k | 2 ≤ k ∧ k < m+2}, L k) ∪
      ⋃ i ∈ {i | 3 ≤ i ∧ i < m+2}, ⋃ j, range (G i j)}

theorem mem_threePieces {m : ℕ} {c : ℕ → ℕ} {L : ℕ → Set Y}
    {G : (i : ℕ) → Fin (c i) → coreRectangle → Y} {v : Fin 3} {x : Y} :
    x ∈ threePieces m L G v ↔ (∃ k, k < m+2 ∧ (k = v.val ∨ v = 2 ∧ 2 ≤ k) ∧ x ∈ L k ∧
        (v ≠ 2 → k = v.val)) ∨
      (v = 2 ∧ ∃ i, 3 ≤ i ∧ i < m+2 ∧ ∃ j, x ∈ range (G i j)) := by
  have hv := v.isLt
  have h2 : v = 2 ↔ v.val = 2 := ⟨fun h => by rw [h]; rfl,fun h => Fin.ext h⟩
  simp only [threePieces,mem_ofPred_eq,mem_union,mem_iUnion,exists_prop]
  constructor
  · rintro (⟨h,hx⟩|⟨h,⟨k,⟨h3,h4⟩,hx⟩|⟨i,⟨h3,h4⟩,hx⟩⟩)
    · exact Or.inl ⟨v.val,by have := mt h2.mpr h; omega,Or.inl rfl,hx,fun _ => rfl⟩
    · exact Or.inl ⟨k,h4,Or.inr ⟨h,h3⟩,hx,fun h' => (h' h).elim⟩
    · exact Or.inr ⟨h,i,h3,h4,hx⟩
  · rintro (⟨k,h1,h3,hx,h4⟩|⟨h,i,h3,h4,hx⟩)
    · by_cases h : v = 2
      · refine Or.inr ⟨h,Or.inl ⟨k,⟨?_,h1⟩,hx⟩⟩
        have := h2.mp h
        rcases h3 with h3|h3 <;> omega
      · exact Or.inl ⟨h,h4 h ▸ hx⟩
    · exact Or.inr ⟨h,Or.inr ⟨i,⟨h3,h4⟩,hx⟩⟩

/-- The strips of the first two interfaces, the first ones in a prescribed order. -/
def lowStrips {n : ℕ → ℕ} (p : Equiv.Perm (Fin (n 0+1)))
    (G : (i : ℕ) → Fin (stackingHeightSourceCount n i) → coreRectangle → Y)
    (x : Fin (n 0+1+(n 1+1))) : coreRectangle → Y :=
  Sum.elim (fun i => G 1 (p i)) (fun j => G 2 j) (finSumFinEquiv.symm x)

/-- Sheets and strips of a stacking in a compact surface. -/
structure SheetStrips [TopologicalSpace Y] (m : ℕ) (c : ℕ → ℕ) (L : ℕ → Set Y)
    (G : (i : ℕ) → Fin (c i) → coreRectangle → Y) : Prop where
  closed : ∀ i < m+2, IsClosed (L i)
  patch : ∀ i < m+2, sheetPatch ↥(L i)
  LL : ∀ i < m+2, ∀ j < m+2, i ≠ j → Disjoint (L i) (L j)
  cont : ∀ i, 0 < i → i < m+2 → ∀ j, Continuous (G i j) ∧ Function.Injective (G i j)
  GG : ∀ i, 0 < i → i < m+2 → ∀ i', 0 < i' → i' < m+2 → ∀ j j',
      (⟨i,j⟩ : Σ i, Fin (c i)) ≠ ⟨i',j'⟩ → Disjoint (range (G i j)) (range (G i' j'))
  ends : ∀ i, 0 < i → i < m+2 → ∀ j, ∀ k < m+2, ∀ p, G i j p ∈ L k ↔
      (k+1 = i ∧ p.1 = 0) ∨ (k = i ∧ p.1 = 1)

section Pieces
variable [TopologicalSpace Y] {m : ℕ} {n : ℕ → ℕ} {L : ℕ → Set Y}
  {G : (i : ℕ) → Fin (stackingHeightSourceCount n i) → coreRectangle → Y}

theorem SheetStrips.low (S : SheetStrips m (stackingHeightSourceCount n) L G) (hm : 1 ≤ m)
    (p : Equiv.Perm (Fin (n 0+1))) (x : Fin (n 0+1+(n 1+1))) :
    ∃ i j, 0 < i ∧ i < 3 ∧ i < m+2 ∧ lowStrips p G x = G i j ∧
      ∀ up, (ribbonEnds x up).val + 1 = if up then i+1 else i := by
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective x
  rcases y with i|j
  · exact ⟨1,p i,by omega,by omega,by omega,by simp [lowStrips],
      fun up => by cases up <;> rw [ribbonEnds_inl] <;> rfl⟩
  · exact ⟨2,j,by omega,by omega,by omega,by simp [lowStrips],
      fun up => by cases up <;> rw [ribbonEnds_inr] <;> rfl⟩

theorem SheetStrips.low_disj (S : SheetStrips m (stackingHeightSourceCount n) L G) (hm : 1 ≤ m)
    (p : Equiv.Perm (Fin (n 0+1))) :
    Pairwise fun x y => Disjoint (range (lowStrips p G x)) (range (lowStrips p G y)) := by
  intro x y hne
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  have hne' : x ≠ y := fun h => hne (by rw [h])
  rcases x with i|i <;> rcases y with j|j <;>
    simp only [lowStrips,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  · refine S.GG 1 (by omega) (by omega) 1 (by omega) (by omega) _ _ fun h => hne' ?_
    have := eq_of_heq (Sigma.mk.inj h).2
    rw [p.injective this]
  · refine S.GG 1 (by omega) (by omega) 2 (by omega) (by omega) _ _ fun h => ?_
    have := congrArg Sigma.fst h
    simp at this
  · refine S.GG 2 (by omega) (by omega) 1 (by omega) (by omega) _ _ fun h => ?_
    have := congrArg Sigma.fst h
    simp at this
  · refine S.GG 2 (by omega) (by omega) 2 (by omega) (by omega) _ _ fun h => hne' ?_
    have := eq_of_heq (Sigma.mk.inj h).2
    rw [this]

/-- A low strip meets the three pieces exactly in its ends. -/
theorem SheetStrips.low_ends (S : SheetStrips m (stackingHeightSourceCount n) L G) (hm : 1 ≤ m)
    (p : Equiv.Perm (Fin (n 0+1))) (x : Fin (n 0+1+(n 1+1))) (v : Fin 3) (t : coreRectangle) :
    lowStrips p G x t ∈ threePieces m L G v ↔
      (v = ribbonEnds x false ∧ t.1 = 0) ∨ (v = ribbonEnds x true ∧ t.1 = 1) := by
  obtain ⟨i,j,h0,h3,hi,e,st⟩ := S.low hm p x
  have s0 : (ribbonEnds x false).val + 1 = i := by simpa using st false
  have s1 : (ribbonEnds x true).val + 1 = i+1 := by simpa using st true
  have hv := v.isLt
  have v2 : v = 2 ↔ v.val = 2 := ⟨fun h => by rw [h]; rfl,fun h => Fin.ext h⟩
  rw [e,mem_threePieces]
  constructor
  · rintro (⟨k,h1,h2,hx,h4⟩|⟨_,i',h1,h2,j',hx⟩)
    · have key : k = v.val ∨ v.val = 2 ∧ 2 ≤ k := h2.imp id fun h => ⟨v2.mp h.1,h.2⟩
      rcases (S.ends i h0 hi j k h1 t).mp hx with ⟨h5,h6⟩|⟨h5,h6⟩
      · exact Or.inl ⟨Fin.ext (by omega),h6⟩
      · exact Or.inr ⟨Fin.ext (by omega),h6⟩
    · refine (disjoint_left.mp (S.GG i h0 hi i' (by omega) h2 j j' fun h => ?_)
        (mem_range_self t) hx).elim
      have : i = i' := congrArg Sigma.fst h
      omega
  · rintro (⟨h,ht⟩|⟨h,ht⟩)
    · have : v.val+1 = i := by rw [h]; exact s0
      exact Or.inl ⟨v.val,by omega,Or.inl rfl,
        (S.ends i h0 hi j _ (by omega) t).mpr (Or.inl ⟨this,ht⟩),fun _ => rfl⟩
    · have : v.val+1 = i+1 := by rw [h]; exact s1
      exact Or.inl ⟨v.val,by omega,Or.inl rfl,
        (S.ends i h0 hi j _ (by omega) t).mpr (Or.inr ⟨by omega,ht⟩),fun _ => rfl⟩

theorem SheetStrips.pieces_disj (S : SheetStrips m (stackingHeightSourceCount n) L G)
    (hm : 1 ≤ m) : Pairwise fun v w => Disjoint (threePieces m L G v) (threePieces m L G w) := by
  have key (v w : Fin 3) (h : v.val < w.val) :
      Disjoint (threePieces m L G v) (threePieces m L G w) := by
    have hw := w.isLt
    have hv2 : v ≠ 2 := fun e => by rw [e] at h; change 2 < w.val at h; omega
    rw [disjoint_left]
    intro x hx hy
    rw [mem_threePieces] at hx hy
    rcases hx with ⟨k,h1,_,hx,h4⟩|⟨h',_⟩
    swap
    · exact hv2 h'
    have hk := h4 hv2
    rcases hy with ⟨l,g1,g2,hy,_⟩|⟨_,i,g1,g2,j,t,rfl⟩
    · have : k ≠ l := by rcases g2 with g|⟨_,g⟩ <;> omega
      exact disjoint_left.mp (S.LL k h1 l g1 this) hx hy
    · rcases (S.ends i (by omega) g2 j k h1 t).mp hx with g|g <;> omega
  intro v w hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h|h
  · exact key v w h
  · exact (key w v h).symm

theorem SheetStrips.pieces_good [T2Space Y] [CompactSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    (S : SheetStrips m (stackingHeightSourceCount n) L G)
    (hm : 1 ≤ m) (one : ∀ i, 3 ≤ i → i < m+2 → stackingHeightSourceCount n i = 1) (v : Fin 3) :
    goodPiece (threePieces m L G v) := by
  by_cases h : v = 2
  · subst h
    convert upper_goodPiece hm one S.closed S.patch S.LL G S.cont S.GG S.ends using 1
    ext x
    simp [threePieces]
  · have e : threePieces m L G v = L v.val := by
      ext x
      simp [threePieces,h]
    have hv := v.isLt
    rw [e]
    exact goodPiece_of_patch (S.closed _ (by omega)) (S.patch _ (by omega))

end Pieces

section Caps
variable [TopologicalSpace Y] {m : ℕ} {n : ℕ → ℕ} {L : ℕ → Set Y}
  {G : (i : ℕ) → Fin (stackingHeightSourceCount n i) → coreRectangle → Y}

/-- Disks `C` attached along the cycles of the ribbon: the cycle of a disk consists of
edges `Ed d` of strips and arcs `A d` of rims. -/
structure CycleCaps (a : Fin (n 1+1) ↪ Fin (n 0+1)) (e : Equiv.Perm (Fin (n 1+1)))
    (p : Equiv.Perm (Fin (n 0+1))) (m : ℕ) (L : ℕ → Set Y)
    (G : (i : ℕ) → Fin (stackingHeightSourceCount n i) → coreRectangle → Y)
    (C : Cycles a e → Set Y) (Ed A : SameGapBandDart (n 0+1) (n 1+1) → Set Y) : Prop where
  closed : ∀ q, IsClosed (C q)
  patch : ∀ q, sheetPatch ↥(C q)
  disj : Pairwise fun q r => Disjoint (C q) (C r)
  edge : ∀ d, IsClosed (Ed d) ∧ IsPathConnected (Ed d) ∧
    Ed d ⊆ range (lowStrips p G (physicalSideLabels d).1) ∩ C (Quotient.mk _ d)
  rim : ∀ d, IsClosed (A d) ∧ IsPathConnected (A d) ∧
    A d ⊆ threePieces m L G (dartSheet d) ∩ C (Quotient.mk _ d)
  Ed_disj : Pairwise fun c d => Disjoint (Ed c) (Ed d)
  A_disj : Pairwise fun c d => Disjoint (A c) (A d)
  turn : ∀ d, (Ed d ∩ A d).Nonempty ∧ (A d ∩ Ed (face a e d)).Nonempty
  meet : ∀ d d' x, x ∈ A d → x ∈ Ed d' → d' = d ∨ d' = face a e d
  bound : ∀ q x, x ∈ C q → (∃ v, x ∈ threePieces m L G v) ∨ (∃ y, x ∈ range (lowStrips p G y)) →
    ∃ d, Quotient.mk _ d = q ∧ x ∈ Ed d ∪ A d
  corner : ∀ d v x, x ∈ Ed d → x ∈ threePieces m L G v → ∃ d', x ∈ A d'
  strip : ∀ d y x, x ∈ A d → x ∈ range (lowStrips p G y) → ∃ d', x ∈ Ed d'
  all : ∀ x, (∃ v, x ∈ threePieces m L G v) ∨ (∃ y, x ∈ range (lowStrips p G y)) ∨ ∃ q, x ∈ C q

variable {a : Fin (n 1+1) ↪ Fin (n 0+1)} {e : Equiv.Perm (Fin (n 1+1))}
  {p : Equiv.Perm (Fin (n 0+1))} {C : Cycles a e → Set Y}
  {Ed A : SameGapBandDart (n 0+1) (n 1+1) → Set Y}

theorem CycleCaps.cycle (K : CycleCaps a e p m L G C Ed A) {d d'} {x : Y} (h : x ∈ A d)
    (h' : x ∈ Ed d') : (Quotient.mk _ d' : Cycles a e) = Quotient.mk _ d := by
  rcases K.meet d d' x h h' with rfl|rfl
  · rfl
  · exact (Quotient.sound (Relation.EqvGen.rel d (face a e d) rfl)).symm

theorem SheetStrips.ribbonCover [T2Space Y] [CompactSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    (S : SheetStrips m (stackingHeightSourceCount n) L G) (hm : 1 ≤ m)
    (one : ∀ i, 3 ≤ i → i < m+2 → stackingHeightSourceCount n i = 1)
    (K : CycleCaps a e p m L G C Ed A) :
    RibbonCover ribbonEnds (face a e) (fun d => (physicalSideLabels d).1) dartRev
      (threePieces m L G) (fun x => range (lowStrips p G x)) C Ed A := by
  have cont (x) : Continuous (lowStrips p G x) ∧ Function.Injective (lowStrips p G x) := by
    obtain ⟨i,j,h0,_,hi,eq,_⟩ := S.low hm p x
    rw [eq]
    exact S.cont i h0 hi j
  have ne (x : Fin (n 0+1+(n 1+1))) : ribbonEnds x false ≠ ribbonEnds x true := by
    obtain ⟨i,j,_,_,_,_,st⟩ := S.low hm p x
    intro h
    have h0 : (ribbonEnds x false).val + 1 = i := by simpa using st false
    have h1 : (ribbonEnds x true).val + 1 = i+1 := by simpa using st true
    rw [h] at h0
    omega
  exact {
    U_disj := S.pieces_disj hm
    B_disj := S.low_disj hm p
    C_disj := K.disj
    U_prim := fun v => (S.pieces_good hm one v).2
    B_prim := fun x => (strip_goodPiece (cont x).1 (cont x).2).2
    C_prim := fun q => (goodPiece_of_patch (K.closed q) (K.patch q)).2
    st_ne := ne
    joint := fun x up => by
      cases up
      · refine rectangle_contact_path (cont x).1 0 fun t => ?_
        rw [S.low_ends hm p x]
        constructor
        · rintro (h|h)
          · exact h.2
          · exact (ne x h.1).elim
        · exact fun h => Or.inl ⟨rfl,h⟩
      · refine rectangle_contact_path (cont x).1 1 fun t => ?_
        rw [S.low_ends hm p x]
        constructor
        · rintro (h|h)
          · exact (ne x h.1.symm).elim
          · exact h.2
        · exact fun h => Or.inr ⟨rfl,h⟩
    only := by
      rintro x v ⟨_,h,t,rfl⟩
      rcases (S.low_ends hm p x v t).mp h with h|h
      · exact ⟨false,h.1⟩
      · exact ⟨true,h.1⟩
    edge := fun d => (K.edge d).2
    rim := fun d => ⟨(K.rim d).2.1,by rw [ribbonEnds_rim]; exact (K.rim d).2.2⟩
    turn := K.turn
    next := fun d => (ribbonEnds_face a e d).trans (ribbonEnds_rim d).symm
    capB := by
      intro q x y hq hy
      have edge (d) (h : y ∈ Ed d) : (physicalSideLabels d).1 = x := by
        by_contra hne
        exact disjoint_left.mp (S.low_disj hm p hne) ((K.edge d).2.2 h).1 hy
      obtain ⟨d,rfl,h|h⟩ := K.bound q y hq (Or.inr ⟨x,hy⟩)
      · exact ⟨d,rfl,edge d h,h⟩
      · obtain ⟨d',h'⟩ := K.strip d x y h hy
        exact ⟨d',K.cycle h h',edge d' h',h'⟩
    capU := by
      intro q v y hq hy
      have rim (d) (h : y ∈ A d) : ribbonEnds (physicalSideLabels d).1 (!dartRev d) = v := by
        rw [ribbonEnds_rim]
        by_contra hne
        exact disjoint_left.mp (S.pieces_disj hm hne) ((K.rim d).2.2 h).1 hy
      obtain ⟨d,rfl,h|h⟩ := K.bound q y hq (Or.inl ⟨v,hy⟩)
      · obtain ⟨d',h'⟩ := K.corner d v y h hy
        exact ⟨d',(K.cycle h' h).symm,rim d' h',h'⟩
      · exact ⟨d,rfl,rim d h,h⟩
    cover := by
      choose J fJ P hP eP using fun v => (S.pieces_good hm one v).1
      choose J' fJ' P' hP' eP' using fun x => (strip_goodPiece (cont x).1 (cont x).2).1
      refine ⟨(Σ v, J v) ⊕ (Σ x, J' x) ⊕ Cycles a e,inferInstance,
        Sum.elim (fun z => P z.1 z.2) (Sum.elim (fun z => P' z.1 z.2) C),?_,?_,?_⟩
      · rintro (z|z|q)
        · exact hP _ _
        · exact hP' _ _
        · exact ⟨K.closed q,(K.patch q).2⟩
      · intro x
        rcases K.all x with ⟨v,h⟩|⟨y,h⟩|⟨q,h⟩
        · rw [eP v] at h
          obtain ⟨j,h⟩ := mem_iUnion.mp h
          exact ⟨.inl ⟨v,j⟩,h⟩
        · rw [eP' y] at h
          obtain ⟨j,h⟩ := mem_iUnion.mp h
          exact ⟨.inr (.inl ⟨y,j⟩),h⟩
        · exact ⟨.inr (.inr q),h⟩
      · rintro (z|z|q)
        · refine Or.inl ⟨z.1,?_⟩
          rw [eP z.1]
          exact subset_iUnion (P z.1) z.2
        · refine Or.inr (Or.inl ⟨z.1,?_⟩)
          rw [eP' z.1]
          exact subset_iUnion (P' z.1) z.2
        · exact Or.inr (Or.inr ⟨q,Subset.rfl⟩) }

theorem SheetStrips.ribbonHeights [T2Space Y] [CompactSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    (S : SheetStrips m (stackingHeightSourceCount n) L G) (hm : 1 ≤ m)
    (one : ∀ i, 3 ≤ i → i < m+2 → stackingHeightSourceCount n i = 1)
    (K : CycleCaps a e p m L G C Ed A) :
    RibbonHeights ribbonEnds (face a e) (threePieces m L G)
      (fun x => range (lowStrips p G x)) C Ed A := by
  have H := S.ribbonCover hm one K
  have emb (x) : IsClosedEmbedding (lowStrips p G x) := by
    obtain ⟨i,j,h0,_,hi,eq,_⟩ := S.low hm p x
    rw [eq]
    exact (S.cont i h0 hi j).1.isClosedEmbedding (S.cont i h0 hi j).2
  refine ⟨fun v => (S.pieces_good hm one v).1.isClosed,fun x => (emb x).isClosed_range,K.closed,
    fun d => (K.edge d).1,fun d => (K.rim d).1,K.all,K.Ed_disj,K.A_disj,K.meet,
    fun x => Function.extend (lowStrips p G x) (fun t => t.1.val) 0,fun x => ?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let h := (emb x).isEmbedding.toHomeomorph
    have eq : (range (lowStrips p G x)).domRestrict
        (Function.extend (lowStrips p G x) (fun t => t.1.val) 0) =
        fun y => (h.symm y).1.val := by
      funext y
      obtain ⟨t,rfl⟩ := h.surjective y
      rw [h.symm_apply_apply]
      exact (emb x).injective.extend_apply _ _ t
    rw [eq]
    exact continuous_subtype_val.comp (continuous_fst.comp h.symm.continuous)
  · rintro x up _ hU ⟨t,rfl⟩
    beta_reduce
    rw [(emb x).injective.extend_apply]
    have hne := H.st_ne x
    rcases (S.low_ends hm p x _ t).mp hU with ⟨h1,h2⟩|⟨h1,h2⟩ <;> cases up
    · simp [h2]
    · exact (hne h1.symm).elim
    · exact (hne h1).elim
    · simp [h2]

/-- Sheets, strips and disks along the ribbon cycles form a surface of first
rational rank `2 γ`. -/
theorem SheetStrips.rank [T2Space Y] [CompactSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    [PathConnectedSpace Y] (S : SheetStrips m (stackingHeightSourceCount n) L G) (hm : 1 ≤ m)
    (one : ∀ i, 3 ≤ i → i < m+2 → stackingHeightSourceCount n i = 1)
    (K : CycleCaps a e p m L G C Ed A) (fin : firstRationalRank Y < Cardinal.aleph0) {γ b : ℕ}
    (h₁ : n 0+1 = γ+b) (h₂ : n 1+1 = γ+1) : firstRationalRank Y = ↑(2*γ) :=
  ribbon_heights_rank (S.ribbonCover hm one K) (S.ribbonHeights hm one K) fin h₁ h₂

end Caps

end SteklovLean.Realization.Finite.BridgeScale
