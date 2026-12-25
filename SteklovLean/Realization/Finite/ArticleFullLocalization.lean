module

public import SteklovLean.Realization.Finite.ArticleFullFrontier
public import SteklovLean.Realization.Finite.ArticleFullSheetGraph
public import SteklovLean.Realization.Finite.HorizontalLogRadius

@[expose] public section

/-! A uniform source neighbourhood for the full sheet chart and its rim. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d ρ : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def fullSourceBand (p : HalfCylinder (Real.artanh c)) (ρ : ℝ) :=
  ⋃ y ∈ fullAnnulus ρ, fullSourceDisk p (400*ρ) y (ρ/8)

theorem fullBase_radius (hc : 0 < c) (hc1 : c < 1) (p q : HalfCylinder (Real.artanh c)) :
    physicalRadiusFlatDisplacement (physicalProjectedCoordinates p q) =
      fullHorizontalRadius p (annulusCylinderPosition c q) := by
  unfold fullHorizontalRadius
  rw [← annulusPhysicalPoleRadiusBetween_eq_actual_projection]
  exact (projected_radius_coordinates hc hc1 p q).symm

theorem fullBase_le_chord (hc : 0 < c) (hc1 : c < 1) (p q : HalfCylinder (Real.artanh c)) :
    physicalRadiusFlatDisplacement (physicalProjectedCoordinates p q) ≤ centreDistance p q := by
  rw [fullBase_radius hc hc1]
  have h := fullHorizontalRadius_lipschitz p (annulusCylinderPosition c q) (annulusCylinderPosition c p)
  have hz : fullHorizontalRadius p (annulusCylinderPosition c p) = 0 := by
    simp [fullHorizontalRadius]
  rw [hz,sub_zero,norm_sub_rev,← dist_eq_norm] at h
  exact h

theorem fullSourceBand_bounds :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ}, 0 < c → c < 1 → 1/4 ≤ neckScale c →
      0 < ρ → ρ ≤ δ → ∀ p q : HalfCylinder (Real.artanh c), q ∈ fullSourceBand p ρ →
        ρ/2 ≤ centreDistance p q ∧ centreDistance p q ≤ 15*ρ := by
  obtain ⟨δ,hδ,H⟩ := physicalProjectedCoordinates_uniform_bilipschitz
  obtain ⟨η,hη,E⟩ := short_chord_projection
  refine ⟨min (min (δ/400) (1/800)) (η/30),by positivity,?_⟩
  intro c ρ hc hc1 hn hp hs p q hq
  obtain ⟨y,hy,hu,hd⟩ := mem_iUnion₂.mp hq
  obtain ⟨hs',hs''⟩ := le_min_iff.mp hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs'
  change ‖cylinderPoleCoordinates p q‖ < 400*ρ at hu
  rw [mem_closedBall,dist_eq_norm] at hd
  have hb := abs_le.mp (physicalRadiusFlatDisplacement_sub_le (physicalProjectedCoordinates p q) y)
  have hh : ρ ≤ physicalRadiusFlatDisplacement y :=
    (Real.le_sqrt hp.le ((sq_nonneg _).trans hy.1)).mpr hy.1
  have hv : physicalRadiusFlatDisplacement y ≤ 4*ρ := Real.sqrt_le_iff.mpr ⟨by positivity,hy.2⟩
  have hl := (H hc hc1 p q p (by linarith) (by simp [cylinderPoleCoordinates_self,hδ.le])).1
  have hz : physicalProjectedCoordinates p p = 0 := by
    rw [← fullPlane_base hc hc1,sub_self,map_zero]
  rw [hz,sub_zero,cylinderPoleCoordinates_self,show ((0,0) : ℝ × ℝ) = 0 from rfl,sub_zero] at hl
  have hshort : centreDistance p q ≤ η := by
    have h := centreDistance_flat_upper (neckScale_pos hc hc1) p q (by linarith)
    linarith [(physicalRadiusFlatDisplacement_norm_bounds (physicalProjectedCoordinates p q)).1]
  have he := E hc hc1 hn p q hshort
  have er : annulusPhysicalPoleRadiusBetween p q =
      physicalRadiusFlatDisplacement (physicalProjectedCoordinates p q) :=
    projected_radius_coordinates hc hc1 p q
  rw [er] at he
  constructor <;> linarith [fullBase_le_chord hc hc1 p q]

theorem fullSourceBand_rim (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c)
    (hp : 0 < ρ) (p q : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ)
    (hu : centreDistance p q ≤ 15*ρ)
    (hs : 3+2*|f q| < ‖annulusCylinderPosition c q‖) (hf : |f q| ≤ 1/6400)
    (hy : fullSheetPlane hc hc1 p f q ∈ fullCircle ρ) :
    q ∈ fullSourceBand p ρ ∧ ρ ≤ centreDistance p q := by
  let u := cylinderPoleCoordinates p q
  have hx : ‖u‖ < 400*ρ := by
    have h := cylinderPoleChordSeparation_ge_flatRadius_div_three p q
    change physicalRadiusFlatDisplacement u / 3 ≤ _ at h
    have hl := ambient_chord_lower hn p q
    unfold centreDistance at hu
    linarith [(physicalRadiusFlatDisplacement_norm_bounds u).1]
  let y := fullSheetPlane hc hc1 p f q
  have hd : ‖physicalProjectedCoordinates p q - y‖ ≤ ρ/8 := by
    rw [norm_sub_rev]
    apply (fullSheetPlane_error hc hc1 p q f hs).trans
    change |f q| * (2*‖u‖) ≤ _
    linarith [mul_le_mul_of_nonneg_right hf (norm_nonneg u)]
  have hmem : physicalProjectedCoordinates p q ∈ closedBall y (ρ/8) := by
    rwa [mem_closedBall,dist_eq_norm]
  refine ⟨mem_iUnion₂.mpr ⟨y,fullCircle_subset hp hy,hx,hmem⟩,?_⟩
  change physicalRadiusFlatDisplacement y = 4*ρ at hy
  linarith [(abs_le.mp (physicalRadiusFlatDisplacement_sub_le (physicalProjectedCoordinates p q) y)).1,
    fullBase_le_chord hc hc1 p q]

theorem fullSheet_graph_frontier :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c τ d : ℝ} (hc : 0 < c) (hc1 : c < 1),
      1/4 ≤ neckScale c → 0 < τ → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData c U V, sheetBands A τ d → separateShells A τ →
      horizontalFrontier A τ d → ∀ (i : Fin 2) (j : U),
      let p := (A.fullPole j).val
      let ρ := Real.sqrt τ
      let f := doublingSheets τ d A i
      let S := {q | ρ/2 ≤ centreDistance p q ∧ centreDistance p q ≤ 15*ρ}
      400*ρ < (p.1 : ℝ)-Real.artanh c →
      ContinuousOn (outerSheet c f) S →
      (∀ q ∈ S, 3+2*|f q| < ‖annulusCylinderPosition c q‖) →
      (∀ q ∈ S, |f q| ≤ 1/6400) →
      (∀ q ∈ S, ∀ z ∈ S, |f q - f z| * ‖cylinderPoleCoordinates p z‖ ≤
        annulusRadius c p.1 / 16 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖) →
      ∃ (g : ℝ × ℝ → HalfCylinder (Real.artanh c)) (v : ℝ × ℝ → ℝ),
        ContinuousOn g (fullAnnulus ρ) ∧ ContinuousOn v (fullAnnulus ρ) ∧
        MapsTo g (fullAnnulus ρ) S ∧
        (∀ x ∈ fullAnnulus ρ, fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v x) =
          outerSheet c f (g x)) ∧
        g '' range (fullRay (4*ρ)) = frontier (removedRegion A τ d i (.inl j)) ∧
        MapsTo g (fullCircle ρ) (verticalSheets A τ d i) := by
  obtain ⟨δ₁,h₁,H₁⟩ := fullSourceBand_bounds
  obtain ⟨δ₂,h₂,H₂⟩ := fullSheet_graph
  refine ⟨min δ₁ (δ₂/400),by positivity,?_⟩
  intro c τ d hc hc1 hn ht hs A hb hsep hfr i j p ρ f S hm hcont hflat hf hd
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  have hr : 1/4 ≤ annulusRadius c p.1 :=
    hn.trans (le_mul_of_one_le_right (neckScale_pos hc hc1).le (Real.one_le_cosh _))
  have hsub : fullSourceBand p ρ ⊆ S := fun q hq =>
    H₁ hc hc1 hn hp (le_min_iff.mp hs).1 p q hq
  have hδ : 400*ρ ≤ δ₂ := by
    have h : ρ ≤ δ₂/400 := (le_min_iff.mp hs).2
    linarith
  have hw : 4*ρ + ρ/8 < annulusRadius c p.1 * (400*ρ/4) := by
    linarith [mul_le_mul_of_nonneg_right hr hp.le]
  have hh (q) (hq : q ∈ fullSourceBand p ρ) :
      |f q| ≤ min (annulusRadius c p.1 / 16) (ρ/8/(2*(400*ρ))) := by
    apply (hf q (hsub hq)).trans
    apply le_min (by linarith)
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨g,v,hg,hv,hgS,he,hinv⟩ := H₂ hc hc1 p (400*ρ) ρ (ρ/8) f (by positivity)
    hδ hm hp (by positivity) hw (hcont.mono hsub) (fun q h => hflat q (hsub h))
    hh (fun q h z hz => hd q (hsub h) z (hsub hz))
  have gS : MapsTo g (fullAnnulus ρ) S := fun _ h => hsub (hgS h)
  have e (x) (hx : x ∈ fullAnnulus ρ) : fullSheetPlane hc hc1 p f (g x) = x := by
    rw [fullSheetPlane,← he x hx,Homeomorph.symm_apply_apply,
      articlePregluingVerticalGraphProjection_point]
  have hl (x) (hx : x ∈ fullAnnulus ρ) : centreDistance p (g x) < 16*ρ :=
    (gS hx).2.trans_lt (by linarith)
  have ha : MapsTo g (fullCircle ρ) (baseAway A ρ) := by
    intro y hy k
    have hy' := fullCircle_subset hp hy
    have hu := gS hy'
    by_cases h : Sum.inl j = k
    · subst k
      exact (fullSourceBand_rim hc hc1 hn hp p (g y) f hu.2 (hflat _ hu) (hf _ hu)
        (by rw [e y hy']; exact hy)).2
    · exact le_of_not_gt fun hk => disjoint_left.mp (hsep h) (hl y hy').le
        (show centreDistance (seamPole A k) (g y) ≤ 16*ρ by linarith)
  refine ⟨g,v,hg,hv,gS,he,fullCircle_image_eq hc hc1 ht hb hsep hfr i j g hg hl ha e ?_,?_⟩
  · intro q hq hu x hx
    have hq' : q ∈ S := ⟨by have h : ρ ≤ centreDistance p q := hq (.inl j); linarith,hu⟩
    exact hinv q (fullSourceBand_rim hc hc1 hn hp p q f hu (hflat _ hq') (hf _ hq') hx).1
      (fullCircle_subset hp hx)
  · intro y hy
    refine ⟨ha hy,mem_iInter.mpr fun k => ?_⟩
    by_cases hk : Sum.inl j = k
    · subst k
      right
      change 4*ρ ≤ fullHorizontalRadius p (outerSheet c f (g y))
      rw [← fullSheetPlane_radius hc hc1,e y (fullCircle_subset hp hy)]
      exact (show physicalRadiusFlatDisplacement y = 4*ρ from hy).ge
    · left
      change 16*ρ ≤ centreDistance (seamPole A k) (g y)
      exact le_of_not_gt fun hu => disjoint_left.mp (hsep hk)
        (hl y (fullCircle_subset hp hy)).le hu.le

end SteklovLean.Realization.Finite.BridgeScale
