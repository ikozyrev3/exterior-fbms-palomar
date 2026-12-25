module

public import SteklovLean.Realization.Finite.ArticleMatchedFullGraphs

@[expose] public section

/-! Comparing two signed sheets above the same point of the full tangent plane. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p q z : HalfCylinder (Real.artanh c))

include hc hc1 in
theorem fullPair_chord (hq : ‖cylinderPoleCoordinates p q‖ ≤ 1/1000)
    (hz : ‖cylinderPoleCoordinates p z‖ ≤ 1/1000) :
    centreDistance q z ≤ 12 * annulusRadius c p.1 *
      ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖ := by
  let x := cylinderPoleCoordinates p q
  let y := cylinderPoleCoordinates p z
  have ht : |(q.1 : ℝ)-p.1| ≤ 1/1000 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le x).trans hq
  have hn := neckScale_pos hc hc1
  have hr := annulusRadius_pos hc hc1 p.1
  have hb : annulusRadius c q.1 ≤ 2*annulusRadius c p.1 := by
    have h := radial_increment hn (ht.trans (by norm_num : (1:ℝ)/1000 ≤ 1))
    linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_left ht hr.le]
  have ht' : |(z.1 : ℝ)-q.1| ≤ ‖x-y‖ := by
    rw [abs_sub_comm,← sub_sub_sub_cancel_right (q.1 : ℝ) z.1 p.1,← Real.norm_eq_abs]
    exact norm_fst_le (x-y)
  have he : ((y.2-x.2 : ℝ) : Real.Angle) = (z.2 : Real.Angle)-q.2 := by
    simp only [x,y,cylinderPoleCoordinates,Real.Angle.coe_sub,Real.Angle.coe_toReal,
      sub_sub_sub_cancel_right]
  have ha : angleChord (z.2-q.2) ≤ ‖x-y‖ := by
    rw [← he]
    apply (angleChord_coe_le_abs _).trans
    rw [abs_sub_comm,← Real.norm_eq_abs]
    exact norm_snd_le (x-y)
  have hs : 2*‖x-y‖ ≤ 1 := by
    change ‖x‖ ≤ _ at hq
    change ‖y‖ ≤ _ at hz
    linarith [norm_sub_le x y]
  have h := ambient_chord_upper hn q z hs (by unfold cylinderPoleChordSeparation; linarith)
  exact h.trans (by change _ ≤ 12 * annulusRadius c p.1 * ‖x-y‖
                    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y))])

include hc hc1 in
theorem fullNormal_close (hq : ‖cylinderPoleCoordinates p q‖ ≤ 1/1000) :
    1/2 ≤ inner ℝ (articleAnnulusCylinderNormal c q) (articleAnnulusCylinderNormal c p) := by
  let N := articleAnnulusCylinderNormal c
  have h : ‖N q-N p‖ ≤ 1/2 := by
    unfold N
    rw [fullNormal_lift p q,fullNormal_lift p p,cylinderPoleCoordinates_self]
    apply (fullNormal_lip hc hc1 _ _ _ _).trans
    simp only [add_zero,add_sub_cancel_left]
    have a := (norm_fst_le _).trans hq
    have b := (norm_snd_le _).trans hq
    rw [Real.norm_eq_abs] at a b
    change |(cylinderPoleCoordinates p q).1| + |(cylinderPoleCoordinates p q).2| ≤ _
    linarith
  have hu : inner ℝ (N p) (N p) = 1 := articleAnnulusCylinderNormal_unit c p
  have hn : ‖N p‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hu; nlinarith [norm_nonneg (N p)]
  have he := real_inner_le_norm (N p-N q) (N p)
  rw [inner_sub_left,hu,hn,norm_sub_rev] at he
  change 1/2 ≤ inner ℝ (N q) (N p)
  linarith

theorem fullSheet_vertical (f : HalfCylinder (Real.artanh c) → ℝ)
    (h : 3+2*|f q| < ‖annulusCylinderPosition c q‖)
    (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ)
    (he : fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v y) = outerSheet c f q) :
    v y = inner ℝ (annulusCylinderPosition c q - annulusCylinderPosition c p)
      (articleAnnulusCylinderNormal c p) +
      f q * inner ℝ (articleAnnulusCylinderNormal c q) (articleAnnulusCylinderNormal c p) := by
  have hn := articleAnnulusCylinderNormal_unit c q
  rw [real_inner_self_eq_norm_sq] at hn
  have hn' : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  have heq : outerSheet c f q = annulusCylinderPosition c q + f q • articleAnnulusCylinderNormal c q :=
    (AnnulusGraph.relative_flat (p := annulusCylinderPosition c q)
      (v := articleAnnulusCylinderNormal c q) (h := f q) (by rw [hn',mul_one]; exact h)).1
  have hp : articleAnnulusCylinderNormal c p = annulusNormal p.1 (Real.Angle.toReal p.2) := by
    rw [fullNormal_lift p p,cylinderPoleCoordinates_self]
    simp
  let X := articlePregluingVerticalGraphPoint v y
  have H := (fullAxes_components hc hc1 p.1 (Real.Angle.toReal p.2) X).2.2
  rw [← real_inner_smul_left,← inner_add_left,sub_add_eq_add_sub,← heq,← he,fullPlace_apply,
    add_sub_cancel_left,hp]
  exact ((articlePregluingVerticalGraphPoint_coord2 v y).symm.trans H.symm)

theorem fullSheet_horizontal (f : HalfCylinder (Real.artanh c) → ℝ)
    (h : 3+2*|f q| < ‖annulusCylinderPosition c q‖)
    (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ)
    (he : fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v y) = outerSheet c f q)
    (hq : ‖cylinderPoleCoordinates p q‖ ≤ 1/1000) :
    ‖y - physicalProjectedCoordinates p q‖ ≤ |f q| / 500 := by
  have H := fullSheetPlane_error hc hc1 p q f h
  rw [fullSheetPlane,← he,Homeomorph.symm_apply_apply,
    articlePregluingVerticalGraphProjection_point] at H
  linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (f q))]

theorem fullGraph_order :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
      (p q z : HalfCylinder (Real.artanh c))
      (f g : HalfCylinder (Real.artanh c) → ℝ)
      (u v : ℝ × ℝ → ℝ) (y : ℝ × ℝ),
      ‖cylinderPoleCoordinates p q‖ ≤ δ → ‖cylinderPoleCoordinates p z‖ ≤ δ →
      3+2*|f q| < ‖annulusCylinderPosition c q‖ → 3+2*|g z| < ‖annulusCylinderPosition c z‖ →
      fullPlace hc hc1 p (articlePregluingVerticalGraphPoint u y) = outerSheet c f q →
      fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v y) = outerSheet c g z →
      f q < 0 → 0 < g z → u y < v y := by
  obtain ⟨δ,hδ,H⟩ := physicalProjectedCoordinates_uniform_bilipschitz
  refine ⟨min δ (1/1000),by positivity,?_⟩
  intro c hc hc1 p q z f g u v y hq hz hf hg he he' hneg hpos
  obtain ⟨hq',hq⟩ := le_min_iff.mp hq
  obtain ⟨hz',hz⟩ := le_min_iff.mp hz
  have h₁ := fullSheet_horizontal hc hc1 p q f hf u y he hq
  have h₂ := fullSheet_horizontal hc hc1 p z g hg v y he' hz
  rw [abs_of_neg hneg,norm_sub_rev] at h₁
  rw [abs_of_pos hpos] at h₂
  have hd : centreDistance q z ≤ 24*((-f q)/500 + g z/500) := by
    have h := (H hc hc1 p q z hq' hz').1.trans
      ((norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add h₁ h₂))
    linarith [fullPair_chord hc hc1 p q z hq hz]
  let N := articleAnnulusCylinderNormal c p
  let X := annulusCylinderPosition c
  have hn : inner ℝ N N = 1 := articleAnnulusCylinderNormal_unit c p
  have hn' : ‖N‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hn; nlinarith [norm_nonneg N]
  have hb := real_inner_le_norm (X q-X z) N
  rw [hn',mul_one,← dist_eq_norm,inner_sub_left] at hb
  change inner ℝ (X q) N - inner ℝ (X z) N ≤ centreDistance q z at hb
  rw [fullSheet_vertical hc hc1 p q f hf u y he,fullSheet_vertical hc hc1 p z g hg v y he',
    inner_sub_left,inner_sub_left]
  unfold X N at hb
  linarith only [hb,hd,hneg,hpos,
    mul_le_mul_of_nonpos_left (fullNormal_close hc hc1 p q hq) hneg.le,
    mul_le_mul_of_nonneg_left (fullNormal_close hc hc1 p z hz) hpos.le]

variable {U V : Type} [Fintype U] [Fintype V] {τ d : ℝ} {A : FiniteDoublingData c U V}

omit [Fintype U] [Fintype V] in
theorem fullGraph_away (ht : 0 < τ) (hs : separateShells A τ) (j : U)
    (f : HalfCylinder (Real.artanh c) → ℝ)
    (h : 3+2*|f q| < ‖annulusCylinderPosition c q‖) (hf : |f q| ≤ Real.sqrt τ)
    (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ) (hy : (3*Real.sqrt τ)^2 ≤ articlePregluingRadiusSq y)
    (he : fullPlace hc hc1 (A.fullPole j).val (articlePregluingVerticalGraphPoint v y) =
      outerSheet c f q)
    (hq : ‖cylinderPoleCoordinates (A.fullPole j).val q‖ ≤ 1/1000)
    (hu : q ∈ fullShell (A.fullPole j).val (Real.sqrt τ)) :
    q ∈ baseAway A (Real.sqrt τ) := by
  let p := (A.fullPole j).val
  have hr := Real.sqrt_pos.mpr ht
  intro k
  by_cases hk : Sum.inl j = k
  · subst k
    have hy' : 3*Real.sqrt τ ≤ physicalRadiusFlatDisplacement y :=
      (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hy)).mpr hy
    have H := fullSheet_horizontal hc hc1 p q f h v y he hq
    change Real.sqrt τ ≤ centreDistance p q
    linarith [fullBase_le_chord hc hc1 p q,
      (abs_le.mp (physicalRadiusFlatDisplacement_sub_le y (physicalProjectedCoordinates p q))).2]
  · have hu' : centreDistance p q ≤ 15*Real.sqrt τ := hu.2
    exact le_of_not_gt fun hk' => disjoint_left.mp (hs hk)
      (show centreDistance p q ≤ 16*Real.sqrt τ by linarith)
      (show centreDistance (seamPole A k) q ≤ 16*Real.sqrt τ by linarith)

def fullGraphs.ordered (h : fullGraphs A τ d) :=
  ∀ (hc : 0 < c) (hc1 : c < 1) (j : U) (y : ℝ × ℝ), y ∈ fullAnnulus (Real.sqrt τ) →
    (3*Real.sqrt τ)^2 ≤ articlePregluingRadiusSq y →
    h.graph hc hc1 0 j y < h.graph hc hc1 1 j y

theorem fullGraphs.order_small :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c τ d : ℝ} {A : FiniteDoublingData c U V},
      0 < τ → Real.sqrt τ ≤ ε → 1/4 ≤ neckScale c → separateShells A τ →
      fullShellControl A τ d 1 →
      (∀ q ∈ baseAway A (Real.sqrt τ), 0 < finiteDoublingField τ d A q) →
      ∀ h : fullGraphs A τ d, h.ordered := by
  obtain ⟨δ,hδ,H⟩ := fullGraph_order
  refine ⟨min δ (1/1000)/360,by positivity,?_⟩
  intro c τ d A ht hε hn hs hctl hpos h hc hc1 j y hy hy'
  let p := (A.fullPole j).val
  let g := fun i => (h hc hc1 i j).choose
  let f := doublingSheets τ d A
  have aux (i : Fin 2) :
      ‖cylinderPoleCoordinates p (g i y)‖ ≤ δ ∧
      3+2*|f i (g i y)| < ‖annulusCylinderPosition c (g i y)‖ ∧
      fullPlace hc hc1 p (articlePregluingVerticalGraphPoint (h.graph hc hc1 i j) y) =
        outerSheet c (f i) (g i y) ∧ 0 < finiteDoublingField τ d A (g i y) := by
    obtain ⟨_,_,hm,he,_⟩ := (h hc hc1 i j).choose_spec.choose_spec
    have hq : g i y ∈ fullShell p (Real.sqrt τ) := hm hy
    have hh := (fullShell_coordinates hn (Real.sqrt_pos.mpr ht) p _ hq).2.2
    have hsize := (physicalRadiusFlatDisplacement_norm_bounds _).1.trans hh
    have hu := le_min_iff.mp ((le_div_iff₀ (by norm_num : (0:ℝ)<360)).mp hε)
    obtain ⟨_,_,hflat,_,hf⟩ := hctl i j
    have hsmall : |f i (g i y)| ≤ Real.sqrt τ := (hf _ hq).trans_eq (one_mul _)
    refine ⟨by linarith [hu.1],hflat _ hq,he y hy,hpos _ ?_⟩
    exact fullGraph_away hc hc1 _ ht hs j _ (hflat _ hq) hsmall _ _ hy' (he y hy)
      (by linarith [hu.2]) hq
  obtain ⟨h₀,hf₀,he₀,hp₀⟩ := aux 0
  obtain ⟨h₁,hf₁,he₁,hp₁⟩ := aux 1
  exact H hc hc1 p _ _ _ _ _ _ y h₀ h₁ hf₀ hf₁ he₀ he₁
    (by simpa [f,doublingSheets] using hp₀) (by simpa [f,doublingSheets] using hp₁)

open ForceBallField

theorem matched_fullOrder (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ separateShells A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
          ∃ h : fullGraphs A τ d, h.ordered := by
  obtain ⟨ε,hε,H⟩ := fullGraphs.order_small (U := ZMod γ) (V := ZMod b)
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [P,matched_fullGraphs γ b,matched_fullShellControl γ b one_pos,
    matched_field_positive γ b,waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) hε]
    with d p h s a t F hF
  obtain ⟨z,hz,heq,hd,hd1,hg,hs,he⟩ := h F hF
  obtain ⟨w,hw,_,_,_,hv,_⟩ := p F hF
  obtain ⟨u,hu,_,hc⟩ := s F hF
  obtain ⟨v,hv',_,hp⟩ := a F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst w u v
  refine ⟨z,hz,heq,hd,hd1,hs,he,hg,H (finiteDoublingWaistScale_pos _ _) (t _ hv)
    (critical_neck_lower hd hd1) hs hc ?_ hg⟩
  intro q hq
  exact (mul_pos (finiteDoublingWaistScale_pos _ _)
    (div_pos (doublingSourceGamma_pos γ b) (by positivity))).trans (hp q hq)

end SteklovLean.Realization.Finite.BridgeScale
