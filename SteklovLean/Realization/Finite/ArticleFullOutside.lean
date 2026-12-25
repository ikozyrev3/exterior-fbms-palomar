module

public import SteklovLean.Realization.Finite.ArticleFullOuterPolar
public import SteklovLean.Realization.Finite.ArticleMixedSource

@[expose] public section

noncomputable section
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}
variable {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
variable (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
variable (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)

open FraserSargentProperEmbedding (HalfCylinder)

def fullOutside (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (i : Fin 2) (j : U), ∃ g : seamHalf × Real.Angle → ↥(verticalSheets A τ d i),
      IsOpenEmbedding g ∧
      (∀ φ, (g (seamOrigin,φ)).val = (h.sourceEdge hc hc1 ht i j φ).2.val) ∧
      ∀ x, centreDistance (A.fullPole j).val (g x).val ≤ 16*Real.sqrt τ ∧
        Real.artanh c < ((g x).val.1 : ℝ)

theorem fullOutside_of_small :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c τ d : ℝ} {A : FiniteDoublingData c U V},
    1/4 ≤ neckScale c → Real.sqrt τ ≤ δ → separateShells A τ →
    Continuous (verticalFamily A τ d) → fullShellControl A τ d 1 →
    fullShellDifference A τ d → fullOutside A τ d := by
  obtain ⟨δ,hδ,H⟩ := fullOuterBand_inverse
  refine ⟨δ,hδ,?_⟩
  intro c τ d A hn small hs hv ctl hd h hc hc1 ht i j
  let ρ := Real.sqrt τ
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  let p := (A.fullPole j).val
  let f := doublingSheets τ d A i
  let P := fullSheetPlane hc hc1 p f
  obtain ⟨hm,_,hb,hf,_⟩ := ctl i j
  obtain ⟨g,cg,hg,ig⟩ := H hc hc1 hn hp small p f hm hb hf (hd i j)
  have mem (x) (hx : x ∈ fullOuterBand ρ) : g x ∈ verticalSheets A τ d i := by
    obtain ⟨hl,hu,e⟩ := hg x hx
    have far (k) (ne : Sum.inl j ≠ k) : 16*ρ ≤ centreDistance (seamPole A k) (g x) :=
      le_of_not_gt fun hk => disjoint_left.mp (hs ne) (show centreDistance p (g x) ≤ 16*ρ by
        linarith) hk.le
    constructor
    · intro k
      by_cases eq : Sum.inl j = k
      · subst k; exact hl.le
      exact le_trans (by linarith : ρ ≤ 16*ρ) (far k eq)
    apply mem_iInter.mpr
    intro k
    by_cases eq : Sum.inl j = k
    · subst k
      right
      change 4*ρ ≤ fullHorizontalRadius p (outerSheet c f (g x))
      rw [← fullSheetPlane_radius hc hc1,e]
      exact hx.1
    exact Or.inl (far k eq)
  let u : ↥(fullOuterBand ρ) → ↥(verticalSheets A τ d i) :=
    fun x => ⟨g x.val,mem x.val x.property⟩
  let v : ↥(verticalSheets A τ d i) → ℝ × ℝ := fun q => P q.val
  have cv : Continuous v := by
    have co := hv.comp (continuous_sigmaMk (σ := fun k => ↥(verticalSheets A τ d k)) (i := i))
    have cp : Continuous articlePregluingVerticalGraphProjection := by
      unfold articlePregluingVerticalGraphProjection
      fun_prop
    exact cp.comp ((fullPlace hc hc1 p).symm.continuous.comp co)
  have em : IsEmbedding u := by
    apply IsEmbedding.of_comp _ cv
    · have e : v ∘ u = Subtype.val := funext fun x => (hg _ x.property).2.2
      rw [e]
      exact IsEmbedding.subtypeVal
    exact (continuousOn_iff_continuous_domRestrict.mp cg).subtype_mk _
  have op : IsOpenEmbedding u := by
    refine ⟨em,?_⟩
    let D (q : ↥(verticalSheets A τ d i)) := centreDistance p q.val
    have cd : Continuous D := (centreDistance_continuous hc hc1 p).comp continuous_subtype_val
    have eq : range u = {q | ρ < D q ∧ D q < 15*ρ ∧
        physicalRadiusFlatDisplacement (v q) < 33*ρ/8} := by
      ext q
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨hl,hu,e⟩ := hg _ x.property
        refine ⟨hl,hu,?_⟩
        change physicalRadiusFlatDisplacement (fullSheetPlane hc hc1 p f (g x.val)) < _
        rw [e]
        exact x.property.2
      rintro ⟨hl,hu,hq⟩
      have cut : 4*ρ ≤ physicalRadiusFlatDisplacement (v q) := by
        rcases mem_iInter.mp q.property.2 (.inl j) with hh|hh
        · change 16*ρ ≤ D q at hh
          linarith
        change 4*ρ ≤ physicalRadiusFlatDisplacement (fullSheetPlane hc hc1 p f q.val)
        rw [fullSheetPlane_radius]
        exact hh
      have hy : v q ∈ fullOuterBand ρ := ⟨cut,hq⟩
      exact ⟨⟨v q,hy⟩,Subtype.ext (ig q.val ⟨(by linarith : ρ/2 ≤ D q),hu.le⟩ hy)⟩
    rw [eq]
    exact (isOpen_lt continuous_const cd).inter ((isOpen_lt cd continuous_const).inter
      (isOpen_lt (physicalRadiusFlatDisplacement_continuous.comp cv) continuous_const))
  refine ⟨_,op.comp (fullBandPolar_open hp),?_,?_⟩
  · intro φ
    let x := fullRay (4*ρ) φ
    have hx : x ∈ fullOuterBand ρ := by
      change physicalRadiusFlatDisplacement (fullRay (4*ρ) φ) ∈ Ico _ _
      rw [fullRay_radius (by positivity)]
      exact ⟨le_rfl,by linarith⟩
    have hy : x ∈ fullAnnulus ρ := fullCircle_subset hp (show physicalRadiusFlatDisplacement x = _
      from fullRay_radius (by positivity) _)
    obtain ⟨_,_,map,eq,_⟩ := (h hc hc1 i j).choose_spec.choose_spec
    let q := (h hc hc1 i j).choose x
    have e : P q = x := by
      unfold P fullSheetPlane q
      rw [← eq x hy,Homeomorph.symm_apply_apply,articlePregluingVerticalGraphProjection_point]
    have inv := ig q (map hy) (show P q ∈ fullOuterBand ρ by rwa [e])
    change g (P q) = q at inv
    rw [e] at inv
    simp only [Function.comp_apply,u,fullBandPolar,seamOrigin,zero_mul,add_zero]
    exact inv
  intro x
  let y := fullBandPolar hp x
  obtain ⟨hl,hu,_⟩ := hg _ y.property
  refine ⟨hu.le.trans (by linarith),?_⟩
  let q := g y.val
  have hq : q ∈ fullShell p ρ := ⟨by linarith,hu.le⟩
  have hb' := (fullShell_coordinates hn hp p q hq).2.2
  have hb'' := (norm_fst_le _).trans (physicalRadiusFlatDisplacement_norm_bounds
    (cylinderPoleCoordinates p q)).1
  rw [Real.norm_eq_abs] at hb''
  change |(q.1 : ℝ) - p.1| ≤ _ at hb''
  change Real.artanh c < (q.1 : ℝ)
  change 400*ρ < (p.1 : ℝ)-Real.artanh c at hm
  linarith [(abs_le.mp hb'').1]

end SteklovLean.Realization.Finite.BridgeScale
