module

public import SteklovLean.Realization.Finite.ArticlePolygonSheetEmbedding
public import SteklovLean.Realization.Finite.ArticleSheetFilling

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

variable {c T : ℝ} {J E : Type} [Fintype J] [Finite E]

theorem tubeBase_closed (hT : Real.artanh c ≤ T) : IsClosedEmbedding (tubeBase hT) := by
  let f : Ici T → Ici (Real.artanh c) := inclusion (Ici_subset_Ici.mpr hT)
  have hf : IsClosedEmbedding f :=
    IsClosedEmbedding.inclusion _ (isClosed_Ici.preimage continuous_subtype_val)
  exact hf.prodMap IsClosedEmbedding.id

theorem cutFamily_punctures (v : J → HalfCylinder (Real.artanh c) → ExteriorAmbient)
    (D : J → Set (HalfCylinder (Real.artanh c))) (P : E → Set ExteriorAmbient)
    (hD : ∀ i, IsClosed (D i)) (hb : ∀ i, IsCompact (closure ((D i)ᶜ)))
    (hv : IsClosedEmbedding (fun p : Σ i, ↥(D i) => v p.1 p.2.val))
    (hp : ∀ e, IsCompact (P e)) :
    sheetPunctures ((⋃ i, v i '' D i) ∪ ⋃ e, P e) J := by
  have hc (i) : ContinuousOn (v i) (D i) := by
    have co := hv.continuous.comp (continuous_sigmaMk (σ := fun j => ↥(D j)) (i := i))
    rw [continuousOn_iff_continuous_domRestrict]
    exact co
  have htime : Continuous (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨B,hB⟩ := ((isCompact_iUnion hb).image htime).bddAbove
  let T := max (Real.artanh c) (B+1)
  have hT : Real.artanh c ≤ T := le_max_left _ _
  have ht : B < T := lt_of_lt_of_le (by linarith : B < B+1) (le_max_right _ _)
  have kept (i : J) (q : HalfCylinder T) : tubeBase hT q ∈ D i := by
    by_contra h
    have hh : (q.1 : ℝ) ≤ B :=
      hB ⟨tubeBase hT q,mem_iUnion.mpr ⟨i,subset_closure h⟩,rfl⟩
    exact ht.not_ge (q.1.property.trans hh)
  let g (i : J) (q : HalfCylinder T) : D i := ⟨tubeBase hT q,kept i q⟩
  have hg (i) : IsClosedEmbedding (g i) :=
    IsClosedEmbedding.of_comp IsEmbedding.subtypeVal (tubeBase_closed hT)
  let F := fun i => v i ∘ tubeBase hT
  let R := {q : HalfCylinder (Real.artanh c) | (q.1 : ℝ) ≤ T}
  let C := (⋃ i, v i '' (R ∩ D i)) ∪ ⋃ e, P e
  have compact (i) : IsCompact (R ∩ D i) :=
    (isCompact_time_truncation _ _).inter_right (hD i)
  have hC : IsCompact C := (isCompact_iUnion (fun i =>
    (compact i).image_of_continuousOn ((hc i).mono inter_subset_right))).union (isCompact_iUnion hp)
  have e : ((⋃ i, v i '' D i) ∪ ⋃ e, P e) = sheetUnion F C := by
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
  have hF (i) : IsClosedEmbedding (F i) :=
    hv.comp ((IsClosedEmbedding.sigmaMk (σ := fun k => ↥(D k)) (i := i)).comp (hg i))
  rw [e]
  apply sheetUnion_punctures F hF _ hC
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
  have hx : (⟨j,g j y⟩ : Σ k, ↥(D k)) = ⟨i,g i x⟩ := hv.injective eq
  exact hij (congrArg Sigma.fst hx.symm)

theorem cutSheetUnion_punctures (v : J → HalfCylinder (Real.artanh c) → ℝ)
    (D : J → Set (HalfCylinder (Real.artanh c))) (P : E → Set ExteriorAmbient)
    (hD : ∀ i, IsClosed (D i)) (hb : ∀ i, IsCompact (closure ((D i)ᶜ)))
    (hv : IsClosedEmbedding (fun p : Σ i, ↥(D i) => outerSheet c (v p.1) p.2.val))
    (hp : ∀ e, IsCompact (P e)) :
    sheetPunctures (cutSheetUnion v D P) J := by
  exact cutFamily_punctures (fun i => outerSheet c (v i)) D P hD hb hv hp

theorem verticalUnion_punctures {U V : Type} [Fintype U] [Fintype V]
    {τ d : ℝ} {A : FiniteDoublingData c U V} (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hD : ∀ i, IsClosed (verticalSheets A τ d i))
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (P : E → Set ExteriorAmbient) (hp : ∀ e, IsCompact (P e)) :
    sheetPunctures (retainedSheets A τ d ∪ ⋃ e, P e) (Fin 2) :=
  cutSheetUnion_punctures (doublingSheets τ d A) (verticalSheets A τ d) P hD
    (fun _ => verticalDomain_cocompact hc hc1 A (Real.sqrt_pos.mpr ht) _) hv hp

end SteklovLean.Realization.Finite.BridgeScale
