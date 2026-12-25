module

public import SteklovLean.Realization.Finite.ArticleFilledSheetCuts
public import SteklovLean.Realization.Finite.ArticleHolePaths
public import SteklovLean.Realization.Finite.ArticleRibbonCover

@[expose] public section

/-! Finite unions of closed pieces on which all periods have primitives. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open CartesianCap

variable {Y : Type} [TopologicalSpace Y]

/-- A finite union of closed locally path connected sets. -/
def closedPieces (S : Set Y) : Prop :=
  ∃ (J : Type) (_ : Finite J) (P : J → Set Y),
    (∀ j, IsClosed (P j) ∧ LocallyPathConnectedSpace (P j)) ∧ S = ⋃ j, P j

theorem closedPieces.isClosed {S : Set Y} (h : closedPieces S) : IsClosed S := by
  obtain ⟨J,_,P,hP,rfl⟩ := h
  exact isClosed_iUnion_of_finite fun j => (hP j).1

theorem closedPieces.union {S T : Set Y} (h : closedPieces S) (g : closedPieces T) :
    closedPieces (S ∪ T) := by
  obtain ⟨J,_,P,hP,rfl⟩ := h
  obtain ⟨K,_,Q,hQ,rfl⟩ := g
  refine ⟨J ⊕ K,inferInstance,Sum.elim P Q,?_,?_⟩
  · rintro (j|j)
    · exact hP j
    · exact hQ j
  · ext x
    simp

/-- A primitive on finitely many closed pieces is a primitive on their union. -/
theorem primitive_closed_union [ChartedSpace (ℝ × ℝ) Y] {F : ∀ {x y : Y}, Path x y → ℝ}
    (add : ∀ {x y z : Y} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : Y} (p q : Path x y), p.Homotopic q → F p = F q)
    {J : Type} [Finite J] (P : J → Set Y)
    (hP : ∀ j, IsClosed (P j) ∧ LocallyPathConnectedSpace (P j)) {f : Y → ℝ}
    (hf : ∀ j, pathPrimitive F f (P j)) : pathPrimitive F f (⋃ j, P j) := by
  refine pathPrimitive_of_local add hom f fun x => ?_
  obtain ⟨U,ho,hx,cu⟩ := contractible_patch x.val
  obtain ⟨g,_,hg⟩ := patch_primitive F add hom U cu x.val hx
  have ev : ∀ᶠ y in 𝓝 x.val, ∀ j, y ∈ P j → f y - f x = g y - g x :=
    eventually_all.mpr fun j => pathPrimitive.agree (F := F) (g := g) (hf j) hg (hP j).1 (hP j).2
      ho hx
  obtain ⟨V,hv,op,mem⟩ := mem_nhds_iff.mp (ev.and (ho.mem_nhds hx))
  refine ⟨V,op,mem,?_⟩
  intro a b q hq
  have val (y) (hy : y ∈ (⋃ j, P j) ∩ V) : f y - f x = g y - g x := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy.1
    exact (hv hy.2).1 j hj
  have ha := val a (q.source ▸ hq 0)
  have hb := val b (q.target ▸ hq 1)
  have h : F q = g b - g a := hg q fun t => (hv (hq t).2).2
  change F q = f b - f a
  rw [h]
  linarith

/-- Closed pieces with primitives of all periods. -/
def goodPiece (S : Set Y) : Prop := closedPieces S ∧ primitiveSet S

theorem goodPiece_of_patch [T2Space Y] [CompactSpace Y] {S : Set Y} (hS : IsClosed S)
    (h : sheetPatch S) : goodPiece S := by
  have := h.1
  have pc := isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace S)
  refine ⟨⟨Unit,inferInstance,fun _ => S,fun _ => ⟨hS,h.2⟩,(iUnion_const S).symm⟩,pc,fun F add hom => ?_⟩
  obtain ⟨x,hx⟩ := pc.nonempty
  obtain ⟨f,_,hf⟩ := patch_primitive F add hom S h.1 x hx
  exact ⟨f,hf⟩

/-- Two good pieces with path connected intersection. -/
theorem goodPiece.union [ChartedSpace (ℝ × ℝ) Y] {S T : Set Y} (h : goodPiece S)
    (g : goodPiece T) (hm : IsPathConnected (S ∩ T)) : goodPiece (S ∪ T) := by
  refine ⟨h.1.union g.1,h.2.1.union g.2.1 hm.nonempty,fun F add hom => ?_⟩
  obtain ⟨f,hf⟩ := h.2.2 F add hom
  obtain ⟨k,hk⟩ := g.2.2 F add hom
  obtain ⟨z,hz⟩ := hm.nonempty
  let c := f z - k z
  have off (x) (h1 : x ∈ S) (h2 : x ∈ T) : f x = k x + c := by
    have := primitive_offset hf hk hm Subset.rfl (x := x) (y := z) ⟨h1,h2⟩ hz
    simp only [c]
    linarith
  obtain ⟨u,hu,_⟩ := primitive_glue (F := F) (fun b : Bool => if b then S else T)
    (fun b x => if b then f x else k x + c) (by
      rintro (_|_)
      · exact primitive_shift hk c
      · exact hf) (by
      rintro (_|_) (_|_) x h1 h2
      · rfl
      · exact (off x h2 h1).symm
      · exact off x h1 h2
      · rfl)
  obtain ⟨J,_,P,hP,eS⟩ := h.1
  obtain ⟨K,_,Q,hQ,eT⟩ := g.1
  refine ⟨u,?_⟩
  have e : S ∪ T = ⋃ j : J ⊕ K, (Sum.elim P Q : J ⊕ K → Set Y) j := by
    rw [eS,eT]
    ext x
    simp
  rw [e]
  have one : ∀ j, IsClosed ((Sum.elim P Q : J ⊕ K → Set Y) j) ∧
      LocallyPathConnectedSpace ((Sum.elim P Q : J ⊕ K → Set Y) j) := by
    rintro (j|j)
    · exact hP j
    · exact hQ j
  have two : ∀ j, pathPrimitive F u ((Sum.elim P Q : J ⊕ K → Set Y) j) := by
    rintro (j|j)
    · exact fun p hp => hu true p fun t => by
        change p t ∈ S
        rw [eS]
        exact mem_iUnion.mpr ⟨j,hp t⟩
    · exact fun p hp => hu false p fun t => by
        change p t ∈ T
        rw [eT]
        exact mem_iUnion.mpr ⟨j,hp t⟩
  intro x y p hp
  exact primitive_closed_union (F := F) add hom _ one two p hp

/-- A chain of good pieces `L 0, …, L n` in which `B i` joins `L i` to `L (i+1)`
and all other intersections are empty. -/
theorem goodPiece.chain [ChartedSpace (ℝ × ℝ) Y] {L B : ℕ → Set Y} (n : ℕ)
    (hL : ∀ i ≤ n, goodPiece (L i)) (hB : ∀ i < n, goodPiece (B i))
    (h0 : ∀ i < n, IsPathConnected (L i ∩ B i)) (h1 : ∀ i < n, IsPathConnected (B i ∩ L (i+1)))
    (LL : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → Disjoint (L i) (L j))
    (BB : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (B i) (B j))
    (LB : ∀ i ≤ n, ∀ j < n, i ≠ j → i ≠ j+1 → Disjoint (L i) (B j)) :
    goodPiece ((⋃ i : Fin (n+1), L i) ∪ ⋃ i : Fin n, B i) := by
  induction n with
  | zero =>
    have e : ((⋃ i : Fin (0+1), L i) ∪ ⋃ i : Fin 0, B i) = L 0 := by
      ext x
      simp
    rw [e]
    exact hL 0 le_rfl
  | succ n ih =>
    have old := ih (fun i hi => hL i (by omega)) (fun i hi => hB i (by omega))
      (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
      (fun i hi j hj => LL i (by omega) j (by omega)) (fun i hi j hj => BB i (by omega) j (by omega))
      (fun i hi j hj => LB i (by omega) j (by omega))
    let S := (⋃ i : Fin (n+1), L i) ∪ ⋃ i : Fin n, B i
    have m1 : S ∩ B n = L n ∩ B n := by
      ext x
      constructor
      · rintro ⟨hx|hx,hb⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          have : i.val = n := by
            by_contra hne
            exact disjoint_left.mp (LB i (by omega) n (by omega) hne (by omega)) hi hb
          exact ⟨this ▸ hi,hb⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact (disjoint_left.mp (BB i (by omega) n (by omega) (by omega)) hi hb).elim
      · exact fun hx => ⟨Or.inl (mem_iUnion.mpr ⟨⟨n,by omega⟩,hx.1⟩),hx.2⟩
    have one := old.union (hB n (by omega)) (by
      change IsPathConnected (S ∩ B n)
      rw [m1]
      exact h0 n (by omega))
    have m2 : (S ∪ B n) ∩ L (n+1) = B n ∩ L (n+1) := by
      ext x
      constructor
      · rintro ⟨(hx|hx)|hx,hl⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact (disjoint_left.mp (LL i (by omega) (n+1) le_rfl (by omega)) hi hl).elim
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact (disjoint_left.mp (LB (n+1) le_rfl i (by omega) (by omega) (by omega)) hl hi).elim
        · exact ⟨hx,hl⟩
      · exact fun hx => ⟨Or.inr hx.1,hx.2⟩
    have two := one.union (hL (n+1) le_rfl) (by
      change IsPathConnected ((S ∪ B n) ∩ L (n+1))
      rw [m2]
      exact h1 n (by omega))
    have e : ((⋃ i : Fin (n+1+1), L i) ∪ ⋃ i : Fin (n+1), B i) = S ∪ B n ∪ L (n+1) := by
      ext x
      simp only [mem_union,mem_iUnion,Fin.exists_iff,S]
      constructor
      · rintro (⟨i,hi,hx⟩|⟨i,hi,hx⟩)
        · by_cases h : i = n+1
          · exact Or.inr (h ▸ hx)
          · exact Or.inl (Or.inl (Or.inl ⟨i,by omega,hx⟩))
        · by_cases h : i = n
          · exact Or.inl (Or.inr (h ▸ hx))
          · exact Or.inl (Or.inl (Or.inr ⟨i,by omega,hx⟩))
      · rintro (((⟨i,hi,hx⟩|⟨i,hi,hx⟩)|hx)|hx)
        · exact Or.inl ⟨i,by omega,hx⟩
        · exact Or.inr ⟨i,by omega,hx⟩
        · exact Or.inr ⟨n,by omega,hx⟩
        · exact Or.inl ⟨n+1,by omega,hx⟩
    rw [e]
    exact two

end SteklovLean.Realization.Finite.BridgeScale
