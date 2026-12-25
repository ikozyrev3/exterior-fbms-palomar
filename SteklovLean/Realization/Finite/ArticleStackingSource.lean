module

public import SteklovLean.Realization.Finite.ArticleBridgeAssembly
public import SteklovLean.Realization.Finite.ArticleStackingAttachment

@[expose] public section

/-! The stacking surface as an attachment of its bridge strips to the cut
sheets along the outer arcs. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds


/-- Union of the cut sheets. -/
def stackSheets {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ) (u : ℕ → stackCylinder → ℝ) :
    Set ExteriorAmbient :=
  ⋃ k : Finset.Icc 1 ell, outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)

/-- The half bridges of a stacking, as one index type. -/
abbrev stackBridges (N : ℕ → ℕ) (ell : ℕ) := Σ i : Finset.Ioo 0 ell, Fin (N i)

/-- The family of bridge strips. -/
def stackStrips {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ)
    (D : (i : ℕ) → Fin (N i) → StackHalfBridge) (x : stackBridges N ell) : RectMap :=
  (D x.1 x.2).map ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)

/-- A strip meets the union of the sheets exactly in its two ends. -/
theorem stackStrips_meet {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
    {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (hρ : 0 < ρ)
    (contact : ∀ i ∈ Finset.Ioo 0 ell, ∀ j,
      let P := (D i j).patch ρ (a i j) (o i j) (p i j)
      let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)
      P ∩ sheet i = range ((D i j).arc ρ (a i j) (o i j) (p i j) (-1)) ∧
      P ∩ sheet (i+1) = range ((D i j).arc ρ (a i j) (o i j) (p i j) 1) ∧
      ∀ k ∈ Finset.Icc 1 ell, k ≠ i → k ≠ i+1 → Disjoint P (sheet k)) :
    let F := stackStrips a o p ell ρ D
    ∀ x : stackBridges N ell, range (F x) ∩ stackSheets a o p ell ρ u =
      range (endEdge (F x)) ∪ range (startEdge (F x)) := by
  intro F
  rintro ⟨⟨i,hi⟩,j⟩
  obtain ⟨c1,c2,c3⟩ := contact i hi j
  obtain ⟨e0,e1⟩ := (D i j).map_ends hρ (a i j) (o i j) (p i j)
  change range ((D i j).map ρ (a i j) (o i j) (p i j)) ∩ _ =
    range (endEdge ((D i j).map ρ (a i j) (o i j) (p i j))) ∪
      range (startEdge ((D i j).map ρ (a i j) (o i j) (p i j)))
  rw [e0,e1,StackHalfBridge.map_range,← c1,← c2]
  have hi' := Finset.mem_Ioo.mp hi
  ext X
  constructor
  · rintro ⟨hP,hS⟩
    obtain ⟨⟨k,hk⟩,hX⟩ := mem_iUnion.mp hS
    by_cases h1 : k = i
    · subst h1
      exact Or.inr ⟨hP,hX⟩
    by_cases h2 : k = i+1
    · subst h2
      exact Or.inl ⟨hP,hX⟩
    exact absurd hX (disjoint_left.mp (c3 k hk h1 h2) hP)
  · rintro (⟨hP,hX⟩|⟨hP,hX⟩)
    · exact ⟨hP,mem_iUnion.mpr ⟨⟨i+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,hX⟩⟩
    · exact ⟨hP,mem_iUnion.mpr ⟨⟨i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,hX⟩⟩

theorem stackSurface_attach {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
    {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (hρ : 0 < ρ)
    (closed : IsClosed (stackSheets a o p ell ρ u))
    (valid : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (disj : Pairwise fun x y : stackBridges N ell =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (contact : ∀ i ∈ Finset.Ioo 0 ell, ∀ j,
      let P := (D i j).patch ρ (a i j) (o i j) (p i j)
      let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)
      P ∩ sheet i = range ((D i j).arc ρ (a i j) (o i j) (p i j) (-1)) ∧
      P ∩ sheet (i+1) = range ((D i j).arc ρ (a i j) (o i j) (p i j) 1) ∧
      ∀ k ∈ Finset.Icc 1 ell, k ≠ i → k ≠ i+1 → Disjoint P (sheet k)) :
    let F := stackStrips a o p ell ρ D
    stackSurface a o p ell ρ u D = stackSheets a o p ell ρ u ∪ ⋃ x, range (F x) ∧
    realizesAttachment (stackSheets a o p ell ρ u) (⋃ x, range (F x))
      (fun y : Σ _ : stackBridges N ell, ↥coreAngles => startEdge (F y.1) y.2)
      (fun y : Σ _ : stackBridges N ell, ↥coreAngles => endEdge (F y.1) y.2)
      (bridgeFamilyMap F) := by
  intro F
  constructor
  · unfold stackSurface stackSheets
    congr 1
    ext X
    simp only [mem_iUnion,F,stackStrips,StackHalfBridge.map_range]
    exact ⟨fun ⟨i,j,h⟩ => ⟨⟨i,j⟩,h⟩,fun ⟨⟨i,j⟩,h⟩ => ⟨i,j,h⟩⟩
  refine bridgeFamily_attach F closed (fun x => (D x.1 x.2).map_embedding _ _ _
    (valid x.1 x.1.property x.2)) ?_ ?_
  · intro x y hxy
    change Disjoint (range ((D x.1 x.2).map _ _ _ _)) (range ((D y.1 y.2).map _ _ _ _))
    rw [StackHalfBridge.map_range,StackHalfBridge.map_range]
    exact disj hxy
  exact stackStrips_meet hρ contact

end SteklovLean.Realization.Finite.BridgeScale
