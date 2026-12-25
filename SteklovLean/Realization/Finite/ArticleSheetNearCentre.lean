module

public import SteklovLean.Realization.Finite.ArticleDoublingFramed
public import SteklovLean.Realization.Finite.ArticleHalfRadius
public import SteklovLean.Realization.Finite.ArticleSheetScale

@[expose] public section

/-! Points of a retained sheet of the doubling in a fixed ball around a centre: the base
point is close to the centre, and the horizontal radius is comparable to the distance. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {U V : Type} [Fintype U] [Fintype V]

/-- The position of a centre in space. -/
def centrePoint {c : ℝ} (A : FiniteDoublingData c U V) (e : U ⊕ V) : ExteriorAmbient :=
  annulusCylinderPosition c (seamPole A e)

/-- The horizontal radius in the vertical chart of a centre. -/
def centreRadius {c : ℝ} (A : FiniteDoublingData c U V) (e : U ⊕ V) (X : ExteriorAmbient) : ℝ :=
  Sum.elim (fun i => fullHorizontalRadius (A.fullPole i).val X)
    (fun j => flatRadius (chartPlane ((halfFrame c (A.boundaryAngle j)).symm X))) e

theorem cosh_square_lower {x : ℝ} (hx : 0 ≤ x) : 1+x^2/2 ≤ Real.cosh x := by
  have h5 : x/2 ≤ Real.sinh (x/2) := Real.self_le_sinh_iff.mpr (by linarith)
  have h6 : Real.cosh x = 1+2*Real.sinh (x/2)^2 := by
    have h7 := Real.cosh_two_mul (x/2)
    rw [mul_div_cancel₀ x two_ne_zero,Real.cosh_sq] at h7
    linarith
  rw [h6]
  nlinarith

theorem outer_flat {c : ℝ} (f : HalfCylinder (Real.artanh c) → ℝ) (q : HalfCylinder (Real.artanh c))
    (h : 3+2*|f q| < ‖annulusCylinderPosition c q‖) :
    ‖outerSheet c f q - annulusCylinderPosition c q‖ = |f q| := by
  have hn := articleAnnulusCylinderNormal_unit c q
  rw [real_inner_self_eq_norm_sq] at hn
  have hn' : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  have heq : outerSheet c f q = annulusCylinderPosition c q + f q • articleAnnulusCylinderNormal c q :=
    (AnnulusGraph.relative_flat (p := annulusCylinderPosition c q)
      (v := articleAnnulusCylinderNormal c q) (h := f q) (by rw [hn',mul_one]; exact h)).1
  rw [heq,add_sub_cancel_left,norm_smul,hn',mul_one,Real.norm_eq_abs]

/-- High points of a sheet stay away from all lower points of the catenoid. -/
theorem high_sheet_far {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c)
    (p q : HalfCylinder (Real.artanh c)) (hp : (p.1 : ℝ)+1 ≤ q.1) (hq : 10 ≤ (q.1 : ℝ))
    {f : HalfCylinder (Real.artanh c) → ℝ}
    (hf : |f q| ≤ 1/100*‖annulusCylinderPosition c q‖) :
    1 ≤ ‖outerSheet c f q - annulusCylinderPosition c p‖ := by
  let l := annulusRadius c q.1
  have hp0 : 0 ≤ (p.1 : ℝ) := (show 0 ≤ Real.artanh c from Real.artanh_nonneg hc.le).trans p.1.property
  have hn0 : 0 < neckScale c := by linarith
  have ch : (q.1 : ℝ)^2/2+1 ≤ Real.cosh q.1 := by
    have := cosh_square_lower (show 0 ≤ (q.1 : ℝ) by linarith)
    linarith
  have l1 : 12 ≤ l := by
    unfold l annulusRadius
    nlinarith [Real.cosh_pos (q.1 : ℝ)]
  have l2 : (q.1 : ℝ) ≤ Real.cosh q.1 := by nlinarith
  have up : annulusRadius c p.1 ≤ 2/3*l := by
    have h1 : Real.cosh ((p.1 : ℝ)+1) ≤ Real.cosh q.1 := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; exact hp)
    have h2 : 3/2 ≤ Real.cosh 1 := by have := cosh_square_lower zero_le_one; linarith
    have h3 : Real.cosh p.1*Real.cosh 1 ≤ Real.cosh ((p.1 : ℝ)+1) := by
      rw [Real.cosh_add]
      have := mul_nonneg (Real.sinh_nonneg_iff.mpr hp0) (Real.sinh_nonneg_iff.mpr zero_le_one)
      linarith
    have h4 : Real.cosh p.1 ≤ 2/3*Real.cosh q.1 := by nlinarith [Real.cosh_pos (p.1 : ℝ)]
    unfold l annulusRadius
    nlinarith
  have hD : l/3 ≤ ‖annulusCylinderPosition c q-annulusCylinderPosition c p‖ := by
    rw [← dist_eq_norm,dist_comm]
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [ambient_chord_identity]
    have h1 : (l/3)^2 ≤ (l-annulusRadius c p.1)^2 := by gcongr; linarith
    have h2 : 0 ≤ annulusRadius c p.1*annulusRadius c q.1*angleChord (q.2-p.2)^2 :=
      mul_nonneg (mul_nonneg (annulusRadius_pos hc hc1 _).le (annulusRadius_pos hc hc1 _).le)
        (sq_nonneg _)
    linarith [sq_nonneg (neckScale c*((q.1 : ℝ)-p.1))]
  have sq2 : ‖annulusCylinderPosition c q‖^2 = l^2+annulusHeight c q.1^2 := by
    rw [cylinder_position_components,sphereChart_norm_sq_coords]
    change (l*_)^2+(l*_)^2+annulusHeight c q.1^2 = _
    linear_combination l^2*Real.Angle.cos_sq_add_sin_sq (q.2 : Real.Angle)
  have nl : l ≤ ‖annulusCylinderPosition c q‖ := by
    apply (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp
    rw [sq2]
    linarith [sq_nonneg (annulusHeight c q.1)]
  have nu : ‖annulusCylinderPosition c q‖ ≤ 3*l := by
    have s1 : Real.sqrt (1-c^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have h0 : 0 ≤ (q.1 : ℝ)-Real.artanh c := sub_nonneg.mpr q.1.property
    have h1 : annulusHeight c q.1 ≤ 2*l := by
      have : neckScale c*((q.1 : ℝ)-Real.artanh c) ≤ l := by
        refine mul_le_mul_of_nonneg_left ?_ hn0.le
        linarith [(show 0 ≤ Real.artanh c from Real.artanh_nonneg hc.le)]
      unfold annulusHeight
      linarith
    have h2 : 0 ≤ annulusHeight c q.1 :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hn0.le h0)
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [sq2]
    nlinarith
  have hf' : |f q| ≤ 3/100*l := by linarith
  have e := outer_flat f q (by linarith)
  have tri := norm_sub_le_norm_sub_add_norm_sub (annulusCylinderPosition c q) (outerSheet c f q)
    (annulusCylinderPosition c p)
  rw [norm_sub_rev _ (outerSheet c f q),e] at tri
  linarith

/-- A sheet point in the ball of radius `1/8192` around a centre lies over a base point
near this centre and is much closer to its base point than the base point to the centre. -/
def nearCentres {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) : Prop :=
  ∀ (i : Fin 2), ∀ q ∈ verticalSheets A τ d i, ∀ e,
    let X := outerSheet c (doublingSheets τ d A i) q
    (‖X-centrePoint A e‖ ≤ 1/8192 →
      Real.sqrt τ ≤ centreDistance (seamPole A e) q ∧ centreDistance (seamPole A e) q ≤ 1/4096 ∧
        ‖X-annulusCylinderPosition c q‖ ≤ centreDistance (seamPole A e) q/4) ∧
    (centreDistance (seamPole A e) q ≤ 1/8 →
      ‖X-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4)

theorem window_nearCentres {G L : ℝ} (hg : 0 < G) (hl : 0 < L) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, ((seamPole A k).1 : ℝ) ≤ realizationCriticalHeight d + 1) →
      Real.sqrt τ ≤ ε → smallWindow d τ κ A → nearCentres A τ d := by
  obtain ⟨ε,κ,hε,hκ,shift⟩ := outer_sheet_shift
  refine ⟨ε,κ,hε,hκ,?_⟩
  filter_upwards [relative_small hg hl (show (0:ℝ) < 1/100 by norm_num),
    baseAway_separated (U := U) (V := V) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d rel away hd he hd1 u hu τ A hbg hb hf hh hs hw
  change 0 < d at hd
  intro i q hq e X
  obtain ⟨ht1,rel⟩ := rel u hu
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have sep : poleSeparated A τ q := away u hu A (fun k => (hh (.inl k)).trans (by linarith)) q hq.1
  have dbl : |doublingSheets τ d A i q| = |finiteDoublingField τ d A q| := by
    unfold doublingSheets
    split <;> simp
  have bound (low : (q.1 : ℝ) ≤ realizationCriticalHeight d+2) :
      ‖X-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 :=
    shift hc.1 hc.2 (Real.sqrt_pos.mpr ht) hs (doublingSheets τ d A i) q
      (by rw [dbl]; exact hw q low sep)
  refine ⟨fun hX => ?_,fun hX => bound ?_⟩
  swap
  · have h1 := ambient_chord_lower hn (seamPole A e) q
    have h2 : |(q.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) q :=
      le_add_of_nonneg_right (norm_nonneg _)
    change dist _ _ ≤ _ at hX
    linarith [(abs_le.mp (h2.trans h1)).2,hh e]
  have low : (q.1 : ℝ) ≤ realizationCriticalHeight d+2 := by
    by_contra! hlt
    have hlog : 1 ≤ Real.log (1/d) := by
      rw [one_div,Real.log_inv]
      linarith [(Real.log_lt_iff_lt_exp hd).mpr he]
    have hten : 10 ≤ realizationCriticalHeight d := by
      unfold realizationCriticalHeight
      linarith [(show 0 ≤ Real.artanh (realizationCriticalParameter d) from Real.artanh_nonneg hc.1.le)]
    have h1 := high_sheet_far hc.1 hc.2 hn (seamPole A e) q (by linarith [hh e]) (by linarith)
      (f := doublingSheets τ d A i) (by
        rw [dbl]
        exact (doubling_relative (realizationCriticalParameter_ge_half hd1.le) hc.2 hn ht ht1 q τ hd
          (realizationCriticalParameter_criticality (by linarith)) A hbg hb hf sep).trans
          (mul_le_mul_of_nonneg_right rel (norm_nonneg _)))
    have h2 : ‖X-centrePoint A e‖ ≤ 1/8192 := hX
    have h3 : 1 ≤ ‖X-centrePoint A e‖ := h1
    linarith
  have h1 := bound low
  have h2 : Real.sqrt τ ≤ centreDistance (seamPole A e) q := hq.1 e
  have h3 : ‖X-annulusCylinderPosition c q‖ ≤ centreDistance (seamPole A e) q/4 := by
    linarith
  refine ⟨h2,?_,h3⟩
  have tri := norm_sub_le_norm_sub_add_norm_sub (centrePoint A e) X (annulusCylinderPosition c q)
  rw [norm_sub_rev _ X] at tri
  have h4 : centreDistance (seamPole A e) q = ‖centrePoint A e-annulusCylinderPosition c q‖ :=
    dist_eq_norm _ _
  rw [← h4] at tri
  linarith

/-- In the frame of a half centre the last coordinate is the height over the tangent plane. -/
theorem halfFrame_height {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : Real.Angle) (Z : ExteriorAmbient) :
    let p := boundaryCylinderPoint c θ
    ((halfFrame c θ).symm Z).ofLp 2 =
      inner ℝ (Z-annulusCylinderPosition c p) (articleAnnulusCylinderNormal c p) ∧
    ‖(halfFrame c θ).symm Z-sphereChartXAxis‖ = ‖Z-annulusCylinderPosition c p‖ := by
  intro p
  let L := (halfFrame c θ).symm
  have hθ : ((θ.toReal : ℝ) : Real.Angle) = θ := Real.Angle.coe_toReal θ
  have eP : L (annulusCylinderPosition c p) = sphereChartXAxis := by
    have h := articleAnnulusHalfCenterFrame_maps_chart_axis hc hc1 θ.toReal 0
    rw [halfFrame_apply,hθ] at h
    have h' : halfFrame c θ sphereChartXAxis = annulusCylinderPosition c p := h
    rw [← h']
    exact (halfFrame c θ).symm_apply_apply _
  have eN : L (articleAnnulusCylinderNormal c p) = EuclideanSpace.single 2 1 := by
    have h : (L (articleAnnulusCylinderNormal c p)).ofLp 2 = 1 := by
      have h1 := boundary_normal_component hc hc1 θ.toReal
      rw [show annulusNormal (Real.artanh c) θ.toReal = articleAnnulusCylinderNormal c p from
        (pole_normal p).symm] at h1
      exact h1
    have h2 : ‖L (articleAnnulusCylinderNormal c p)‖^2 = 1 := by
      rw [L.norm_map,← real_inner_self_eq_norm_sq,articleAnnulusCylinderNormal_unit]
    rw [sphereChart_norm_sq_coords,h] at h2
    have h3 : (L (articleAnnulusCylinderNormal c p)).ofLp 0 = 0 := by nlinarith [sq_nonneg ((L (articleAnnulusCylinderNormal c p)).ofLp 1),sq_nonneg ((L (articleAnnulusCylinderNormal c p)).ofLp 0)]
    have h4 : (L (articleAnnulusCylinderNormal c p)).ofLp 1 = 0 := by nlinarith [sq_nonneg ((L (articleAnnulusCylinderNormal c p)).ofLp 1),sq_nonneg ((L (articleAnnulusCylinderNormal c p)).ofLp 0)]
    ext k
    fin_cases k
    · simpa using h3
    · simpa using h4
    · simpa using h
  constructor
  · rw [← L.inner_map_map,map_sub,eP,eN,inner_sub_left,EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]
    simp [sphereChartXAxis,L]
  · rw [← L.norm_map (Z-annulusCylinderPosition c p),map_sub,eP]

/-- Near a centre the horizontal radius of a sheet point is positive, a regular function
of the space, and comparable to the distance to the centre. -/
theorem nearCentres.radius {c τ d : ℝ} {A : FiniteDoublingData c U V} (H : nearCentres A τ d)
    (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c) (ht : 0 < τ) {i : Fin 2}
    {q : HalfCylinder (Real.artanh c)} (hq : q ∈ verticalSheets A τ d i) (e : U ⊕ V)
    (hX : ‖outerSheet c (doublingSheets τ d A i) q-centrePoint A e‖ ≤ 1/8192) :
    let X := outerSheet c (doublingSheets τ d A i) q
    0 < ‖X-centrePoint A e‖ ∧ ‖X-centrePoint A e‖/8 ≤ centreRadius A e X ∧
      centreRadius A e X ≤ 2*‖X-centrePoint A e‖ ∧ ContDiffAt ℝ ∞ (centreRadius A e) X := by
  intro X
  obtain ⟨h1,h2,h3⟩ := (H i q hq e).1 hX
  have hD : 0 < centreDistance (seamPole A e) q := (Real.sqrt_pos.mpr ht).trans_le h1
  obtain ⟨a,b,g⟩ := fullHorizontal_comparison hc hc1 hn (seamPole A e) q (by linarith) h3
  have pos : 0 < ‖X-centrePoint A e‖ := lt_of_lt_of_le (by positivity) g
  refine ⟨pos,?_⟩
  cases e with
  | inl k =>
    refine ⟨a,b.trans (le_mul_of_one_le_left pos.le one_le_two),?_⟩
    have h4 : 0 < fullHorizontalRadius (A.fullPole k).val X :=
      lt_of_lt_of_le (div_pos pos (by norm_num)) a
    let T := physicalRadiusProjection c (A.fullPole k).val.1
      (Real.Angle.toReal ((A.fullPole k).val.2 : Real.Angle))
    have h5 : ContDiffAt ℝ ∞ (fun Y => T (Y-annulusCylinderPosition c (A.fullPole k).val)) X :=
      T.contDiff.contDiffAt.comp X (contDiffAt_id.sub contDiffAt_const)
    exact h5.norm ℝ (norm_pos_iff.mp h4)
  | inr j =>
    let D := centreDistance (seamPole A (.inr j)) q
    let p := boundaryCylinderPoint c (A.boundaryAngle j)
    obtain ⟨e1,e2⟩ := halfFrame_height hc hc1 (A.boundaryAngle j) X
    let W := (halfFrame c (A.boundaryAngle j)).symm X
    have hN : ‖articleAnnulusCylinderNormal c p‖ = 1 := by
      have := articleAnnulusCylinderNormal_unit c p
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [norm_nonneg (articleAnnulusCylinderNormal c p)]
    have quad : |inner ℝ (X-annulusCylinderPosition c p) (articleAnnulusCylinderNormal c p)| ≤
        3/8*D := by
      have q1 := chord_normal_quadratic hc hc1 hn p q (h2.trans (by norm_num))
      have q2 := abs_real_inner_le_norm (X-annulusCylinderPosition c q) (articleAnnulusCylinderNormal c p)
      rw [hN,mul_one] at q2
      have q3 : X-annulusCylinderPosition c p = (X-annulusCylinderPosition c q)+
          (annulusCylinderPosition c q-annulusCylinderPosition c p) := by abel
      rw [q3,inner_add_left]
      refine (abs_add_le _ _).trans ?_
      have q4 : 512*D^2 ≤ D/8 := by
        have : D ≤ 1/4096 := h2
        nlinarith [show 0 < D from hD]
      change |_| ≤ 512*D^2 at q1
      have q5 : ‖X-annulusCylinderPosition c q‖ ≤ D/4 := h3
      linarith
    have g' : 3/4*D ≤ ‖X-annulusCylinderPosition c p‖ := g
    have w1 : ‖W-sphereChartXAxis‖ ≤ 1/8 := by
      rw [e2]
      exact hX.trans (by norm_num)
    have w2 : |W.ofLp 2| ≤ ‖W-sphereChartXAxis‖/2 := by
      rw [e1,e2]
      linarith
    obtain ⟨c1,c2,c3⟩ := half_radius_comparison w1 w2
    rw [e2] at c1 c2
    have c1' : ‖X-centrePoint A (.inr j)‖/2 ≤ flatRadius (chartPlane W) := c1
    refine ⟨le_trans (by linarith) c1',c2,?_⟩
    have c4 : ContDiffAt ℝ ∞ flatRadius (chartPlane W) :=
      flatRadius_contDiffAt (lt_of_lt_of_le (by positivity) c1')
    have c5 : ContDiffAt ℝ ∞ (fun Y => (halfFrame c (A.boundaryAngle j)).symm Y) X :=
      (halfFrame c (A.boundaryAngle j)).symm.toContinuousLinearEquiv.contDiff.contDiffAt
    exact ContDiffAt.comp X (g := flatRadius) c4 (ContDiffAt.comp X (g := chartPlane) c3 c5)

end SteklovLean.Realization.Finite.BridgeScale
