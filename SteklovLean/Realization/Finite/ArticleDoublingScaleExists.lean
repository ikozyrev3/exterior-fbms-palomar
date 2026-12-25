module

public import SteklovLean.Realization.Finite.ArticleDoublingScale
public import SteklovLean.Realization.Finite.ArticleMatchedFullGraphs

@[expose] public section

/-! The scale function exists on the pregluing of both doublings. -/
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

/-- The contact circle of a full bridge lies at horizontal radius `4ρ` near its centre. -/
theorem full_circle_radius {c τ d : ℝ} {A : FiniteDoublingData c U V} (near : nearCentres A τ d)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : Real.sqrt τ ≤ 1/120) (h : fullGraphs A τ d)
    (i : Fin 2) (j : U) (φ : Real.Angle) :
    centreRadius A (.inl j) (h.circle hc hc1 i j φ) = 4*Real.sqrt τ ∧
      ‖h.circle hc hc1 i j φ-centrePoint A (.inl j)‖ ≤ 16*Real.sqrt τ := by
  have hρ := Real.sqrt_pos.mpr ht
  constructor
  · have h1 := fullPlace_radius_sq hc hc1 (A.fullPole j).val
      (articlePregluingVerticalGraphPoint (h.graph hc hc1 i j) (fullRay (4*Real.sqrt τ) φ))
    have h2 : (fullRay (4*Real.sqrt τ) φ).1^2+(fullRay (4*Real.sqrt τ) φ).2^2 = (4*Real.sqrt τ)^2 :=
      fullRay_square _ _
    rw [articlePregluingVerticalGraphPoint_coord0,articlePregluingVerticalGraphPoint_coord1,h2] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1
  · obtain ⟨q,hq,hd,e⟩ := h.circle_source hc hc1 ht i j φ
    have h1 := (near i q hq (.inl j)).2 (hd.trans (by linarith))
    rw [← e]
    have h2 := norm_sub_le_norm_sub_add_norm_sub (outerSheet c (doublingSheets τ d A i) q)
      (annulusCylinderPosition c q) (centrePoint A (.inl j))
    have h3 : ‖annulusCylinderPosition c q-centrePoint A (.inl j)‖ =
        centreDistance (A.fullPole j).val q := by
      rw [← dist_eq_norm,dist_comm]
      rfl
    rw [h3] at h2
    linarith

theorem sphereChart_axis_dist {Y : ExteriorAmbient} (h : ‖Y‖ ≤ 1/2) :
    ‖sphereChart Y-sphereChartXAxis‖ ≤ 2*‖Y‖ := by
  have hY : ‖Y‖ < 1 := by linarith
  have hd := sphereChartDenom_pos_of_norm_lt_one Y hY
  have hc : |Y.ofLp 0| ≤ ‖Y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y (0 : Fin 3)
  have hd2 : 1/2 ≤ sphereChartDenom Y := by
    unfold sphereChartDenom
    linarith [(abs_le.mp hc).2,sq_nonneg ‖Y‖]
  have e := sphereChart_addXAxis_norm_sq_eq_four_div Y hY
  have hN : 0 < ‖sphereChart Y+sphereChartXAxis‖^2 := by rw [e]; positivity
  have hne : sphereChart Y+sphereChartXAxis ≠ 0 := by
    intro h0
    rw [h0] at hN
    simp at hN
  have h1 := sphereChartInverse_norm_sq_distance _ hne
  rw [sphereChartInverse_leftInverse_of_denom_pos _ hd,eq_div_iff hN.ne',e] at h1
  have h2 : 4/sphereChartDenom Y ≤ 8 := by
    rw [div_le_iff₀ hd]
    linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖Y‖)]

/-- The contact arc of a half bridge lies at horizontal radius `4ρ` near its centre. -/
theorem half_arc_radius {c τ d r : ℝ} {A : FiniteDoublingData c U V} (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < τ) (hs : Real.sqrt τ ≤ 1/120) (a : collarAtlas A τ d r) (i : Fin 2) (j : V)
    (hh : ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) (φ : coreAngles) :
    centreRadius A (.inr j) (a.arc i j φ) = 4*Real.sqrt τ ∧
      ‖a.arc i j φ-centrePoint A (.inr j)‖ ≤ 16*Real.sqrt τ := by
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hs
  let y := collarRay ρ φ
  have hy : y ∈ halfAnnulus ρ := collarRay_mem hρ φ
  have hr : articlePregluingRadiusSq y = (4*ρ)^2 := by
    simp only [articlePregluingRadiusSq,y,collarRay,ray]
    linear_combination (4*ρ)^2 * Real.cos_sq_add_sin_sq φ.val
  have hyc : y ∈ halfCollar ρ := by
    refine ⟨hy.1,?_,hr.le⟩
    rw [hr]
    nlinarith
  have e : (halfFrame c (A.boundaryAngle j)).symm (a.arc i j φ) = chartGraph (a.height i j) y :=
    (a.graph_eq i j ht hy).symm
  constructor
  · change flatRadius (chartPlane ((halfFrame c (A.boundaryAngle j)).symm _)) = _
    rw [e,(chartPlane_graph (by linarith) hρ (a.height i j) hyc).1]
    unfold flatRadius
    rw [hr,Real.sqrt_sq (by positivity)]
  · have h1 := (halfFrame_height hc hc1 (A.boundaryAngle j) (a.arc i j φ)).2
    rw [e] at h1
    change _ = ‖a.arc i j φ-centrePoint A (.inr j)‖ at h1
    rw [← h1]
    let Y := articlePregluingVerticalGraphPoint (a.height i j) y
    have h2 : ‖Y‖ ≤ 5*ρ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [sphereChart_norm_sq_coords,articlePregluingVerticalGraphPoint_coord0,
        articlePregluingVerticalGraphPoint_coord1,articlePregluingVerticalGraphPoint_coord2]
      have h3 := sq_le_sq' (abs_le.mp (hh y hy)).1 (abs_le.mp (hh y hy)).2
      change _ ≤ ρ^2 at h3
      unfold articlePregluingRadiusSq at hr
      nlinarith
    refine (sphereChart_axis_dist (Y := Y) (by linarith)).trans ?_
    linarith

/-- On the end regions `t ≥ T+2` the scale function is `λ(t)`; on the sheets below them and
outside the balls of radius `δ` it is bounded above and below by powers of `s = |log τ|`. -/
def doublingScaleEnds {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U V)
    (τ δ C : ℝ) (R : ExteriorAmbient → ℝ) : Prop :=
  ∀ i, ∀ q ∈ verticalSheets A τ d i,
    let X := outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q
    (realizationCriticalHeight d+2 ≤ (q.1 : ℝ) →
      R X = annulusRadius (realizationCriticalParameter d) q.1) ∧
    ((q.1 : ℝ) ≤ realizationCriticalHeight d+2 → (∀ e, δ ≤ ‖X-centrePoint A e‖) →
      (R X)⁻¹ ≤ C ∧ R X ≤ C*|Real.log τ|^10)

theorem window_scale_ends {G δ : ℝ} (hg : 0 < G) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((seamPole A k).1 : ℝ) ≤ realizationCriticalHeight d + 1) → nearCentres A τ d →
      ∀ (P : U ⊕ V → Set ExteriorAmbient) (s : U ⊕ V → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
        doublingScale A τ d δ P s R → doublingScaleEnds A τ δ C R := by
  let L := Real.exp (Real.artanh (Real.sqrt (1/2)) + 2)
  have hL : 0 < L := Real.exp_pos _
  refine ⟨8/δ+L/G^10+4*δ,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hg).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdG hd1 u hu τ A hgap N P s R hR i q hq X
  change 0 < d at hd
  obtain ⟨_,_,H⟩ := hR
  obtain ⟨_,h2,h3,_⟩ := H i q hq
  have hn : 1/4 ≤ neckScale (realizationCriticalParameter d) := critical_neck_lower hd hd1
  constructor
  · intro hT
    refine (h2 fun e => ?_).trans (baseScale_high hT)
    by_contra! hlt
    have h4 := ((N i q hq e).1 (hlt.le.trans hδ1)).2.1
    have h5 := ambient_chord_lower hn (seamPole A e) q
    have h6 : |(q.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) q :=
      le_add_of_nonneg_right (norm_nonneg _)
    change dist _ _ ≤ _ at h4
    linarith [(abs_le.mp (h6.trans h5)).2,hgap e]
  · intro hT hfar
    obtain ⟨l1,l2⟩ := h3 hfar
    unfold realizationCriticalHeight at hT
    rw [one_div] at hT
    have hr : annulusRadius (realizationCriticalParameter d) q.1 ≤ L * d⁻¹ ^ 10 :=
      (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl q.1.property hT).2.1
    have hs : G/d ≤ |Real.log τ| := by
      have e : Real.log τ = u/d := Real.log_exp _
      rw [e]
      refine le_trans ?_ (neg_le_abs _)
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    have hs1 : 1 ≤ |Real.log τ| := ((one_le_div hd).mpr hdG.le).trans hs
    have hp : (G/d)^10 ≤ |Real.log τ|^10 := pow_le_pow_left₀ (by positivity) hs 10
    have hp1 : 1 ≤ |Real.log τ|^10 := one_le_pow₀ hs1
    have e1 : L*d⁻¹^10 = L/G^10*(G/d)^10 := by
      rw [div_pow,inv_pow]
      field_simp
    have h7 : L*d⁻¹^10 ≤ L/G^10*|Real.log τ|^10 := by
      rw [e1]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    have h8 : 0 < 8/δ := by positivity
    have h9 : 0 < L/G^10 := by positivity
    constructor
    · refine (inv_anti₀ (by positivity) l1).trans ?_
      rw [inv_div]
      linarith
    · refine l2.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hp1 hδ.le,mul_nonneg h8.le (zero_le_one.trans hp1)]

/-- The centres are at distance more than `4δ` from each other. -/
def centresApart {c : ℝ} (A : FiniteDoublingData c U V) (δ : ℝ) : Prop :=
  ∀ e f, e ≠ f → 4*δ < ‖centrePoint A e-centrePoint A f‖

/-- All data for the scale function which do not concern the single bridges, and the scale
of the half bridges, under the window bounds. -/
theorem window_scale {G K L ε₀ : ℝ} (hg : 0 < G) (hK : 0 < K) (hL : 0 < L) (he : 0 < ε₀) :
    ∃ δ C ε κ : ℝ, (0 < δ ∧ 2*δ ≤ 1/8192) ∧ 0 < C ∧ 0 < ε ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      seamGap A ε₀ → Real.sqrt τ ≤ ε → smallWindow d τ κ A → smallWindow d τ 1 A →
      properCutPair τ d A → collarBound A τ d (1/2) → separateShells A τ →
      IsClosedEmbedding (verticalFamily A τ d) →
      nearCentres A τ d ∧ sheetsRegular A τ d ∧ centresApart A δ ∧
      ∀ {r : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs V), D.valid a K →
      (∀ j : V, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j)) →
      (∀ j, smoothMiddle τ (D.B j)) →
      (∀ j, ∃ s, halfBridgeScale D a j s) ∧
      (∀ i j φ, centreRadius A (.inr j) (a.arc i j φ) = 4*Real.sqrt τ ∧
        ‖a.arc i j φ-centrePoint A (.inr j)‖ < δ) ∧
      (∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
        (h : fullGraphs A τ d) i j φ,
        centreRadius A (.inl j) (h.circle hu hu1 i j φ) = 4*Real.sqrt τ ∧
        ‖h.circle hu hu1 i j φ-centrePoint A (.inl j)‖ < δ) ∧
      ∀ (P : U ⊕ V → Set ExteriorAmbient) (s : U ⊕ V → ExteriorAmbient → ℝ), (∀ e, IsClosed (P e)) →
        (Pairwise fun e f => Disjoint (P e) (P f)) →
        (∀ e, centreScale A (Real.sqrt τ) e (P e) (s e)) →
        (∀ e, ∀ X ∈ retainedSheets A τ d, X ∈ P e →
          centreRadius A e X = 4*Real.sqrt τ ∧ ‖X-centrePoint A e‖ < δ) →
        ∃ R, doublingScale A τ d δ P s R ∧ doublingScaleEnds A τ δ C R := by
  obtain ⟨ε₁,κ₁,hε₁,hκ₁,graphs⟩ := window_collarGraphs (U := U) (V := V) (η := 1) hg one_pos
  obtain ⟨ε₂,κ₂,hε₂,hκ₂,near⟩ := window_nearCentres (U := U) (V := V) hg hL
  obtain ⟨s,_,wide⟩ := window_wideAtlas (U := U) (V := V) hg
  let δ := min (1/16384) (ε₀/8)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : 2*δ ≤ 1/8192 := by linarith [min_le_left (1/16384) (ε₀/8)]
  obtain ⟨C,hC,ends⟩ := window_scale_ends (U := U) (V := V) hg hδ hδ1
  refine ⟨δ,C,min (min ε₁ ε₂) (min (1/120) (δ/17)),min κ₁ κ₂,⟨hδ,hδ1⟩,hC,by positivity,by positivity,?_⟩
  filter_upwards [ends,graphs,wide,near,doubling_half_scale (U := U) (V := V) hg hK,
    doubling_sheets_immersed (U := U) (V := V) hg hL,baseAway_separated (U := U) (V := V) hg,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d fin gr wd nr sc imm away hd hd1 u hu τ A hbg hbw hfw hp hgap hs hw hw1 hprop hb hsep emb
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ := Real.sqrt_pos.mpr ht
  obtain ⟨hs1,hs2⟩ := le_min_iff.mp hs
  obtain ⟨s1,s2⟩ := le_min_iff.mp hs1
  obtain ⟨s3,s4⟩ := le_min_iff.mp hs2
  have s5 : 16*Real.sqrt τ < δ := by linarith
  have hh (k) : ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 :=
    (hgap.1 (.inl k)).trans (by linarith)
  have mono {κ' : ℝ} (hk : min κ₁ κ₂ ≤ κ') : smallWindow d τ κ' A := fun q h1 h2 =>
    (hw q h1 h2).trans (mul_le_mul_of_nonneg_right hk hρ.le)
  have N : nearCentres A τ d := nr u hu A hbg hbw hfw hgap.1 s2 (mono (min_le_right _ _))
  have im := imm u hu A hbg hbw hfw hp
  have reg : sheetsRegular A τ d := fun i q hq => im q (away u hu A hh q hq.1) i
  have apart : centresApart A δ := by
    intro e f hef
    have h1 := (hgap.2 e f hef).trans (ambient_chord_lower hn (seamPole A e) (seamPole A f))
    have h2 : δ ≤ ε₀/8 := min_le_right _ _
    have h3 : dist (annulusCylinderPosition c (seamPole A e)) (annulusCylinderPosition c (seamPole A f)) =
        ‖centrePoint A e-centrePoint A f‖ := dist_eq_norm _ _
    rw [h3] at h1
    linarith
  refine ⟨N,reg,apart,?_⟩
  intro r a D hD hf hS
  obtain ⟨_,H⟩ := gr u hu A hh s1 (mono (min_le_left _ _)) hprop r a
  have ht' (i j) (y) (hy : y ∈ halfAnnulus (Real.sqrt τ)) : |a.height i j y| ≤ Real.sqrt τ := by
    simpa only [one_mul] using ((H i j).2.2 y hy).1
  refine ⟨fun j => ?_,fun i j φ => ?_,fun hu' hu1 h i j φ => ?_,?_⟩
  · exact sc u hu A hh hp hw1 hb hsep im (wd u hu A hh hw1 hb hsep) a D hD j (hf j) (hS j)
      (fun i => ⟨(H i j).2.1,ht' i j⟩)
  · obtain ⟨h1,h2⟩ := half_arc_radius hc.1 hc.2 ht s3 a i j (ht' i j) φ
    exact ⟨h1,h2.trans_lt s5⟩
  · obtain ⟨h1,h2⟩ := full_circle_radius N hu' hu1 ht s3 h i j φ
    exact ⟨h1,h2.trans_lt s5⟩
  · intro P s pc pd hP con
    suffices H : ∃ R, doublingScale A τ d δ P s R by
      obtain ⟨R,hR⟩ := H
      exact ⟨R,hR,fin u hu A hgap.1 N P s R hR⟩
    refine doubling_scale hc.1 hc.2 hn ht hδ hδ1 emb reg N apart pc pd hP con

end SteklovLean.Realization.Finite.BridgeScale
