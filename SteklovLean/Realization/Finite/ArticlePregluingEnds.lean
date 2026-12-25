module

public import SteklovLean.Realization.Finite.ArticleStackingEnds

@[expose] public section

/-! Compact decomposition for the union of the outer auxiliary sheets and
finitely many extended bridges. The exponential is used only on the
retained parameter sets, which avoid the singular centres. -/
noncomputable section
open Set Topology Filter
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open CompactComplementEnds

variable {c : ℝ} {J E : Type} [Finite J] [Finite E]
    (v : J → HalfCylinder (Real.artanh c) → ℝ)
    (D : J → Set (HalfCylinder (Real.artanh c))) (P : E → Set ExteriorAmbient)

def outerSheet (c : ℝ) (f : HalfCylinder (Real.artanh c) → ℝ) :=
  auxiliaryTail (c := c) (T := Real.artanh c) le_rfl f

def cutSheetUnion :=
  (⋃ i, outerSheet c (v i) '' D i) ∪ ⋃ e, P e

theorem cutSheetUnion_decomposition (hD : ∀ i, IsClosed (D i))
    (hb : ∀ i, IsCompact (closure ((D i)ᶜ)))
    (hc : ∀ i, ContinuousOn (outerSheet c (v i)) (D i)) (hp : ∀ e, IsCompact (P e)) :
    ∀ᶠ T : ℝ in atTop, ∃ hT : Real.artanh c ≤ T,
      ∃ C : Set ExteriorAmbient, IsCompact C ∧ cutSheetUnion v D P =
        sheetUnion (fun i => auxiliaryTail hT (v i ∘ tubeBase hT)) C := by
  have htime : Continuous (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨B,hB⟩ := ((isCompact_iUnion hb).image htime).bddAbove
  filter_upwards [eventually_gt_atTop B,eventually_ge_atTop (Real.artanh c)] with T hT' hT
  have kept (i : J) (q : HalfCylinder T) : tubeBase hT q ∈ D i := by
    by_contra h
    have hh : (q.1 : ℝ) ≤ B :=
      hB ⟨tubeBase hT q,mem_iUnion.mpr ⟨i,subset_closure h⟩,rfl⟩
    exact hT'.not_ge (q.1.property.trans hh)
  let R := {q : HalfCylinder (Real.artanh c) | (q.1 : ℝ) ≤ T}
  let C := (⋃ i, outerSheet c (v i) '' (R ∩ D i)) ∪ ⋃ e, P e
  have compact (i : J) : IsCompact (R ∩ D i) :=
    (isCompact_time_truncation _ _).inter_right (hD i)
  refine ⟨hT,C,(isCompact_iUnion (fun i =>
    (compact i).image_of_continuousOn ((hc i).mono inter_subset_right))).union
      (isCompact_iUnion hp),?_⟩
  ext y
  constructor
  · rintro (hy|hy)
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hy
      rcases le_total (q.1 : ℝ) T with h|h
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨i,q,⟨h,hq⟩,rfl⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨i,(⟨q.1.val,h⟩,q.2),rfl⟩)
    · exact Or.inl (Or.inr hy)
  · rintro ((hy|hy)|hy)
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hy
      exact Or.inl (mem_iUnion.mpr ⟨i,q,hq.2,rfl⟩)
    · exact Or.inr hy
    · obtain ⟨i,q,rfl⟩ := mem_iUnion.mp hy
      exact Or.inl (mem_iUnion.mpr ⟨i,tubeBase hT q,kept i q,rfl⟩)

theorem cutSheetUnion_end_count (hD : ∀ i, IsClosed (D i))
    (hb : ∀ i, IsCompact (closure ((D i)ᶜ)))
    (hc : ∀ i, ContinuousOn (outerSheet c (v i)) (D i)) (hp : ∀ e, IsCompact (P e))
    {k : ℕ} (h : ∀ᶠ T : ℝ in atTop, ∀ hT : Real.artanh c ≤ T,
      ∀ C : Set ExteriorAmbient, IsCompact C →
      Nat.card (SourceEnd ↥(sheetUnion (fun i => auxiliaryTail hT (v i ∘ tubeBase hT)) C)) = k) :
    Nat.card (SourceEnd ↥(cutSheetUnion v D P)) = k := by
  obtain ⟨T,⟨hT,C,hC,e⟩,H⟩ := ((cutSheetUnion_decomposition v D P hD hb hc hp).and h).exists
  rw [e]
  exact H hT C hC

def doublingSheets {I L : Type} [Fintype I] [Fintype L] (τ d : ℝ)
    (A : FiniteDoublingData c I L) (i : Fin 2) (q : HalfCylinder (Real.artanh c)) :=
  if i = 0 then -finiteDoublingField τ d A q else finiteDoublingField τ d A q

def endCountOnCuts (k : ℕ) (v : J → HalfCylinder (Real.artanh c) → ℝ) : Prop :=
  ∀ (D : J → Set (HalfCylinder (Real.artanh c))) (P : E → Set ExteriorAmbient),
    (∀ i, IsClosed (D i)) → (∀ i, IsCompact (closure ((D i)ᶜ))) →
    (∀ i, ContinuousOn (outerSheet c (v i)) (D i)) → (∀ e, IsCompact (P e)) →
    Nat.card (SourceEnd ↥(cutSheetUnion v D P)) = k

theorem stacking_cut_ends (n : ℕ → ℕ) (m : ℕ)
    (w : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (q tau s : ℝ) (hq : 0 < q) (hs : ‖p.2.2‖ < s) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m w p) s
    let f := fun i : Fin (m+2) => stackingSheetField (m+2) (stackingHeightSourceCount n)
      (stackingPhysicalAngle n m w p) (stackingPhysicalWaist n m w q tau p) α (i.val+1)
    endCountOnCuts (E := E) (c := 4/5) (m+2) f := by
  intro α f D P hD hb hc hp
  exact cutSheetUnion_end_count f D P hD hb hc hp (stacking_ends n m w p q tau s hq hs)


end SteklovLean.Realization.Finite.BridgeScale
