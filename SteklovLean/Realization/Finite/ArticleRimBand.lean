module

public import SteklovLean.Realization.Finite.ArticleHalfRimProjection
public import SteklovLean.Realization.Finite.ArticleVerticalCuts
public import SteklovLean.Realization.Finite.BridgeProjectionUniform

@[expose] public section

/-! Uniform lower bound on the horizontal component of a short ambient chord. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {c : ℝ}

theorem centreDistance_flat_upper (hn : 0 < neckScale c)
    (p q : HalfCylinder (Real.artanh c)) (h : ‖cylinderPoleCoordinates p q‖ ≤ 1/2) :
    centreDistance p q ≤ 3 * annulusRadius c p.1 * ‖cylinderPoleCoordinates p q‖ := by
  let m := ‖cylinderPoleCoordinates p q‖
  let r := annulusRadius c p.1
  let s := annulusRadius c q.1
  let A := angleChord (q.2-p.2)
  have hm : 0 ≤ m := norm_nonneg _
  have ht : |(q.1 : ℝ)-p.1| ≤ m := by
    rw [← Real.norm_eq_abs]; exact norm_fst_le (cylinderPoleCoordinates p q)
  have ha : A ≤ m := by
    refine (angleChord_le_toReal_abs _).trans ?_
    rw [← Real.norm_eq_abs]; exact norm_snd_le (cylinderPoleCoordinates p q)
  have ha0 : 0 ≤ A := norm_nonneg _
  have hb : neckScale c ≤ r := le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
  have hr := hn.trans_le hb
  have hs : 0 < s := mul_pos hn (Real.cosh_pos _)
  change m ≤ 1/2 at h
  have hd : |s-r| ≤ 2*r*m := (radial_increment hn (ht.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  have hu : s ≤ 2*r := by nlinarith [(abs_le.mp hd).2]
  have H1 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have H2 : r*s*A^2 ≤ r*(2*r)*m^2 := by gcongr
  have H3 : (neckScale c * ((q.1 : ℝ)-p.1))^2 ≤ (r*m)^2 := by
    apply sq_le_sq.mpr
    rw [abs_mul,abs_of_pos hn,abs_of_nonneg (by positivity : 0 ≤ r*m)]
    gcongr
  unfold centreDistance
  apply (sq_le_sq₀ dist_nonneg (show 0 ≤ 3*r*m by positivity)).mp
  rw [ambient_chord_identity]
  change (s-r)^2 + r*s*A^2 + _ ≤ (3*r*m)^2
  linarith [sq_nonneg (r*m)]

theorem short_chord_projection :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ}, 0 < c → c < 1 → 1/4 ≤ neckScale c →
      ∀ p q : HalfCylinder (Real.artanh c), centreDistance p q ≤ δ →
      3 * centreDistance p q ≤ 10 * annulusPhysicalPoleRadiusBetween p q := by
  obtain ⟨C,hC,H⟩ := physicalRadiusNormalizedCoordinates_uniform_quadratic
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨min (r/48) (1/(240*(C+1))),by positivity,?_⟩
  intro c hc hc1 hn p q hd
  let u := cylinderPoleCoordinates p q
  have hu : ‖u‖ ≤ 24 * centreDistance p q := by
    have h := cylinderPoleChordSeparation_ge_flatRadius_div_three p q
    change physicalRadiusFlatDisplacement u / 3 ≤ _ at h
    have hl := ambient_chord_lower hn p q
    unfold centreDistance
    linarith [(physicalRadiusFlatDisplacement_norm_bounds u).1]
  obtain ⟨hd1,hd2⟩ := le_min_iff.mp hd
  rw [le_div_iff₀ (by positivity)] at hd2
  have hm := mul_le_mul_of_nonneg_left hu hC.le
  have hp : 0 ≤ centreDistance p q := dist_nonneg
  have h1 : ‖u‖ ≤ 1/2 := by nlinarith [norm_nonneg u]
  have he := hh (y := u) (by rw [show ((0,0) : ℝ × ℝ) = 0 by rfl,dist_zero_right]; linarith) p.1
  have h2 : 10 * C * ‖u‖ ≤ 1 := by linarith
  have h3 : 9 * ‖u‖ ≤ 10 * physicalRadiusFlatDisplacement
      (physicalRadiusNormalizedCoordinates p.1 u) := by
    have hb := norm_sub_norm_le u (physicalRadiusNormalizedCoordinates p.1 u)
    rw [norm_sub_rev] at hb
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg u),
      (physicalRadiusFlatDisplacement_norm_bounds (physicalRadiusNormalizedCoordinates p.1 u)).1]
  rw [annulusPhysicalPoleRadiusBetween,annulusPhysicalPoleRadius_eq_normalized hc hc1]
  have h4 := centreDistance_flat_upper (neckScale_pos hc hc1) p q h1
  unfold u at h3
  linarith [mul_le_mul_of_nonneg_left h3 (annulusRadius_pos hc hc1 p.1).le]

theorem half_band_arithmetic {ρ a b e A R : ℝ} (hr : 0 < ρ) (hs : ρ ≤ 1/100000)
    (he : a^2+b^2 ≤ e) (hu : e ≤ (17*ρ)^2) (hA : A = 4+4*a+e)
    (hR : R^2 = a^2+b^2) :
    0 < A ∧ (R^2 ≤ (3*ρ)^2 → ¬ (4*ρ*A)^2 ≤ (2*(2*a+e))^2+(4*b)^2) ∧
    ((44/10*ρ)^2 ≤ R^2 → (4*ρ*A)^2 ≤ (2*(2*a+e))^2+(4*b)^2) := by
  have he0 : 0 ≤ e := by nlinarith [sq_nonneg a,sq_nonneg b]
  have he1 : e ≤ ρ/100 := by nlinarith
  have ha := abs_le.mp (show |a| ≤ 17*ρ by
    rw [← abs_of_pos (show 0 < 17*ρ by positivity),← sq_le_sq]
    linarith [sq_nonneg b])
  have hl : 39/10 ≤ A := by linarith
  have hh : A ≤ 41/10 := by linarith
  have hp : 0 < A := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ha.1 he0
  have h₂ := mul_le_mul_of_nonneg_right ha.2 he0
  have h₃ := mul_le_mul_of_nonneg_left he1 hr.le
  have h₄ := (sq_le_sq₀ he0 (by positivity)).mpr he1
  refine ⟨hp,fun h H => ?_,fun h => ?_⟩
  · have hb : (4*ρ*(39/10))^2 ≤ (4*ρ*A)^2 := by gcongr
    linarith only [hb,H,h,hR,h₂,h₃,h₄,sq_pos_of_pos hr]
  · have ht : (4*ρ*A)^2 ≤ (4*ρ*(41/10))^2 := by gcongr
    linarith only [ht,h,hR,h₁,h₃,sq_nonneg e,sq_pos_of_pos hr]

theorem half_chart_band {ρ R : ℝ} (hr : 0 < ρ) (hs : ρ ≤ 1/100000)
    (X : ExteriorAmbient) (hx : ‖X-sphereChartXAxis‖ ≤ 17*ρ)
    (hR : R^2 = (X.ofLp 0-1)^2 + X.ofLp 1^2) :
    X + sphereChartXAxis ≠ 0 ∧ (R^2 ≤ (3*ρ)^2 → ¬ halfCutTest ρ X) ∧
      ((44/10*ρ)^2 ≤ R^2 → halfCutTest ρ X) := by
  let e := ‖X-sphereChartXAxis‖^2
  have he : e = (X.ofLp 0-1)^2 + X.ofLp 1^2 + X.ofLp 2^2 := by
    simp [e,sphereChart_norm_sq_coords,sphereChartXAxis]
  have hA : ‖X+sphereChartXAxis‖^2 = 4+4*(X.ofLp 0-1)+e := by
    rw [he,sphereChart_norm_sq_coords]
    simp [sphereChartXAxis]
    ring
  have hB : ‖X‖^2-1 = 2*(X.ofLp 0-1)+e := by
    rw [he,sphereChart_norm_sq_coords]
    ring
  obtain ⟨hp,H⟩ := half_band_arithmetic hr hs (by linarith [sq_nonneg (X.ofLp 2)])
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hx) hA hR
  unfold halfCutTest
  rw [hB]
  exact ⟨fun h => by simp [h] at hp,H⟩

theorem boundary_frame_band (hc : 0 < c) (hc1 : c < 1)
    (θ : Real.Angle) (Z : ExteriorAmbient) :
    let p := boundaryCylinderPoint c θ
    let X := articleAnnulusInverseFrameLinear c θ.toReal 0 Z
    ‖X-sphereChartXAxis‖ = ‖Z-annulusCylinderPosition c p‖ ∧
    fullHorizontalRadius p Z ^ 2 = (X.ofLp 0-1)^2 + X.ofLp 1^2 := by
  intro p X
  let L := articleAnnulusInverseFrameLinear c θ.toReal 0
  have hL (W : ExteriorAmbient) : ‖L W‖ = ‖W‖ := by
    let R := (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ.toReal : Real.Angle)).symm.trans
      (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0)
    exact R.norm_map W
  have e : annulusCylinderPosition c p = annulusPosition c (Real.artanh c) θ.toReal := by
    have H := annulusCylinderPosition_coe c p.1 θ.toReal
    rw [show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal _] at H
    exact H
  have h : L (Z-annulusCylinderPosition c p) = X-sphereChartXAxis := by
    unfold L
    rw [e,map_sub,articleAnnulusInverseFrameLinear_apply c θ.toReal 0 (annulusPosition _ _ _),
      articleAnnulusHalfCenterFrame_symm_center hc hc1]
  refine ⟨by rw [← h,hL],?_⟩
  change ‖physicalRadiusProjection c (Real.artanh c) θ.toReal _‖ ^ 2 = _
  rw [half_frame_projection_sq hc hc1]
  dsimp only
  unfold L at h
  rw [h]
  simp [sphereChartXAxis]

variable {U V : Type}

def cutChartValid (A : FiniteDoublingData c U V) (j : U ⊕ V) (Z : ExteriorAmbient) : Prop :=
  Sum.elim (fun _ => True) (fun v => articleAnnulusInverseFrameLinear c
    (Real.Angle.toReal (A.boundaryAngle v)) 0 Z + sphereChartXAxis ≠ 0) j

theorem vertical_cut_band :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ {ρ c : ℝ}, 0 < c → c < 1 → 1/4 ≤ neckScale c →
      0 < ρ → ρ ≤ δ → ∀ (A : FiniteDoublingData c U V) (j : U ⊕ V)
      (q : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ),
      |f q| ≤ κ*ρ → centreDistance (seamPole A j) q ≤ 16*ρ →
      let Z := outerSheet c f q
      cutChartValid A j Z ∧
      (centreDistance (seamPole A j) q ≤ 2*ρ → ¬ verticalCutTest A ρ j Z) ∧
      (15*ρ ≤ centreDistance (seamPole A j) q → verticalCutTest A ρ j Z) := by
  obtain ⟨d,k,hd,hk,H⟩ := outer_sheet_shift
  obtain ⟨b,hb,B⟩ := short_chord_projection
  refine ⟨min d (min (b/16) (1/100000)),k/4,by positivity,by positivity,?_⟩
  intro ρ c hc hc1 hn hr hs A j q f hf hq Z
  obtain ⟨hs₁,hs'⟩ := le_min_iff.mp hs
  obtain ⟨hs₂,hs₃⟩ := le_min_iff.mp hs'
  let p := seamPole A j
  let W := annulusCylinderPosition c q
  let P := annulusCylinderPosition c p
  have hw : ‖Z-W‖ ≤ ρ/16 := by
    have hh := H hc hc1 (by positivity : 0 < ρ/4) (by linarith) f q (by linarith)
    exact hh.trans (by linarith)
  have he : ‖W-P‖ = centreDistance p q := by rw [centreDistance,dist_comm,dist_eq_norm_sub]
  have hu : ‖Z-P‖ ≤ centreDistance p q + ρ/16 := by
    have ht := dist_triangle Z W P
    simp only [dist_eq_norm_sub] at ht
    linarith
  have h0 : fullHorizontalRadius p P = 0 := by simp [P,fullHorizontalRadius]
  have hl : centreDistance p q ≤ 2*ρ → fullHorizontalRadius p Z ≤ 3*ρ := by
    intro h
    linarith [fullHorizontalRadius_lipschitz p Z P]
  have hh : 15*ρ ≤ centreDistance p q → 44/10*ρ ≤ fullHorizontalRadius p Z := by
    intro h
    have ht := B hc hc1 hn p q (hq.trans (by linarith))
    rw [annulusPhysicalPoleRadiusBetween_eq_actual_projection] at ht
    change 3 * centreDistance p q ≤ 10 * fullHorizontalRadius p W at ht
    rw [norm_sub_rev] at hw
    linarith [fullHorizontalRadius_lipschitz p W Z]
  have hz : ‖Z-P‖ ≤ 17*ρ := by linarith
  have hpos : 0 ≤ fullHorizontalRadius p Z := norm_nonneg _
  cases j with
  | inl u =>
    change True ∧ (_ → ¬ 4*ρ ≤ fullHorizontalRadius p Z) ∧ (_ → 4*ρ ≤ fullHorizontalRadius p Z)
    exact ⟨trivial,fun h => by linarith [hl h],fun h => by linarith [hh h]⟩
  | inr v =>
    obtain ⟨e,r⟩ := boundary_frame_band hc hc1 (A.boundaryAngle v) Z
    obtain ⟨hv,hi,ho⟩ := half_chart_band hr hs₃ _ (e.le.trans hz) r
    exact ⟨hv,fun h => hi ((sq_le_sq₀ hpos (by positivity)).mpr (hl h)),
      fun h => ho ((sq_le_sq₀ (by positivity) hpos).mpr (hh h))⟩

end SteklovLean.Realization.Finite.BridgeScale
