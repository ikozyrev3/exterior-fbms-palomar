module

public import SteklovLean.Realization.Finite.ArticlePolygonCapRank
public import SteklovLean.Realization.Finite.ArticlePrimitivePieces

@[expose] public section

/-! Sheets of a stacking from the third one on, with the strips between them. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]

theorem strip_goodPiece {G : coreRectangle → Y} (hc : Continuous G)
    (hi : Function.Injective G) : goodPiece (range G) := by
  have e := hc.isClosedEmbedding hi
  exact goodPiece_of_patch e.isClosed_range
    (sheetPatch.homeomorph e.isEmbedding.toHomeomorph rectangle_sheetPatch)

/-- Disjoint contractible sheets `L 0, …, L (m+1)` and strips `G i j`, where a
strip of interface `i` joins sheet `i-1` to sheet `i`. With single strips from
the third interface on, the sheets from `L 2` on and these strips form one piece
on which periods have primitives. -/
theorem upper_goodPiece [ChartedSpace (ℝ × ℝ) Y] {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℕ}
    (one : ∀ i, 3 ≤ i → i < m+2 → c i = 1)
    {L : ℕ → Set Y} (closed : ∀ i < m+2, IsClosed (L i)) (patch : ∀ i < m+2, sheetPatch ↥(L i))
    (LL : ∀ i < m+2, ∀ j < m+2, i ≠ j → Disjoint (L i) (L j))
    (G : (i : ℕ) → Fin (c i) → coreRectangle → Y)
    (cont : ∀ i, 0 < i → i < m+2 → ∀ j, Continuous (G i j) ∧ Function.Injective (G i j))
    (GG : ∀ i, 0 < i → i < m+2 → ∀ i', 0 < i' → i' < m+2 → ∀ j j',
      (⟨i,j⟩ : Σ i, Fin (c i)) ≠ ⟨i',j'⟩ → Disjoint (range (G i j)) (range (G i' j')))
    (ends : ∀ i, 0 < i → i < m+2 → ∀ j, ∀ k < m+2, ∀ p, G i j p ∈ L k ↔
      (k+1 = i ∧ p.1 = 0) ∨ (k = i ∧ p.1 = 1)) :
    goodPiece ((⋃ k ∈ {k | 2 ≤ k ∧ k < m+2}, L k) ∪
      ⋃ i ∈ {i | 3 ≤ i ∧ i < m+2}, ⋃ j, range (G i j)) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  let B := fun i => ⋃ j, range (G (i+3) j)
  have single (i : ℕ) (hi : i < n) : ∃ j, B i = range (G (i+3) j) := by
    have h := one (i+3) (by omega) (by omega)
    have h0 : 0 < c (i+3) := by omega
    refine ⟨⟨0,h0⟩,Subset.antisymm (iUnion_subset fun j => ?_)
      (subset_iUnion (fun j => range (G (i+3) j)) ⟨0,h0⟩)⟩
    rw [show j = ⟨0,h0⟩ from Fin.ext (by have := j.isLt; omega)]
  have path0 (i : ℕ) (hi : i < n) : IsPathConnected (L (i+2) ∩ B i) := by
    obtain ⟨j,e⟩ := single i hi
    rw [e]
    refine rectangle_contact_path (cont _ (by omega) (by omega) j).1 0 fun p => ?_
    rw [ends (i+3) (by omega) (by omega) j (i+2) (by omega) p]
    constructor
    · rintro (h|h)
      · exact h.2
      · omega
    · exact fun h => Or.inl ⟨by omega,h⟩
  have path1 (i : ℕ) (hi : i < n) : IsPathConnected (B i ∩ L (i+1+2)) := by
    obtain ⟨j,e⟩ := single i hi
    rw [e,inter_comm]
    refine rectangle_contact_path (cont _ (by omega) (by omega) j).1 1 fun p => ?_
    rw [ends (i+3) (by omega) (by omega) j (i+1+2) (by omega) p]
    constructor
    · rintro (h|h)
      · omega
      · exact h.2
    · exact fun h => Or.inr ⟨by omega,h⟩
  have main := goodPiece.chain (L := fun i => L (i+2)) (B := B) n
    (fun i hi => goodPiece_of_patch (closed _ (by omega)) (patch _ (by omega)))
    (fun i hi => by
      obtain ⟨j,e⟩ := single i hi
      rw [e]
      exact strip_goodPiece (cont _ (by omega) (by omega) j).1 (cont _ (by omega) (by omega) j).2)
    path0 path1 (fun i hi j hj h => LL _ (by omega) _ (by omega) (by omega))
    (fun i hi j hj h => by
      refine disjoint_iUnion_left.mpr fun a => disjoint_iUnion_right.mpr fun b => ?_
      refine GG _ (by omega) (by omega) _ (by omega) (by omega) a b fun e => h ?_
      have := congrArg Sigma.fst e
      simpa using this)
    (fun i hi j hj h1 h2 => by
      rw [disjoint_left]
      intro x hx hb
      obtain ⟨a,p,rfl⟩ := mem_iUnion.mp hb
      rcases (ends _ (by omega) (by omega) a _ (by omega) p).mp hx with h|h <;> omega)
  convert main using 1
  ext x
  simp only [mem_union,mem_iUnion,mem_ofPred_eq,exists_prop,Fin.exists_iff,B]
  constructor
  · rintro (⟨k,⟨h1,h2⟩,hx⟩|⟨i,⟨h1,h2⟩,hx⟩)
    · obtain ⟨k,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
      exact Or.inl ⟨k,by omega,hx⟩
    · obtain ⟨i,rfl⟩ : ∃ l, i = l+3 := ⟨i-3,by omega⟩
      exact Or.inr ⟨i,by omega,hx⟩
  · rintro (⟨k,h1,hx⟩|⟨i,h1,hx⟩)
    · exact Or.inl ⟨k+2,⟨by omega,by omega⟩,hx⟩
    · exact Or.inr ⟨i+3,⟨by omega,by omega⟩,hx⟩

end SteklovLean.Realization.Finite.BridgeScale
