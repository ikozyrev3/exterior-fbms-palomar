module

public import SteklovLean.Realization.Finite.ArticleCollarRim

@[expose] public section

/-! Exact parametrization of the frontier of each deleted half-centre region. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

theorem collarLift_le_distance (hn : 1/4 ≤ neckScale c) (θ : Real.Angle)
    (q : HalfCylinder (Real.artanh c)) :
    ‖collarLift θ q‖ ≤ 24 * centreDistance (boundaryCylinderPoint c θ) q := by
  let p := boundaryCylinderPoint c θ
  let u := cylinderPoleCoordinates p q
  have h := cylinderPoleChordSeparation_ge_flatRadius_div_three p q
  change physicalRadiusFlatDisplacement u / 3 ≤ _ at h
  have hl := ambient_chord_lower hn p q
  change ‖u‖ ≤ 24 * dist (annulusCylinderPosition c p) (annulusCylinderPosition c q)
  linarith [(physicalRadiusFlatDisplacement_norm_bounds u).1]

theorem half_frontier_localize (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hb : sheetBands A τ d) (hs : separateShells A τ) (hf : horizontalFrontier A τ d)
    (i : Fin 2) (j : V) (q : HalfCylinder (Real.artanh c))
    (hq : q ∈ frontier (removedRegion A τ d i (.inr j))) :
    q ∈ baseAway A (Real.sqrt τ) ∧
    centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q ≤ 15*Real.sqrt τ ∧
    physicalRadiusFlatDisplacement (collarCoord c (A.boundaryAngle j)
      (outerSheet c (doublingSheets τ d A i) q)) = 4*Real.sqrt τ := by
  rw [removedRegion_frontier hc hc1 ht hb hs] at hq
  have hr := Real.sqrt_pos.mpr ht
  have hu : centreDistance (seamPole A (.inr j)) q < 16*Real.sqrt τ := hq.2
  obtain ⟨k,hl,hd,he⟩ := hf i q hq.1
  have ek : k = Sum.inr j := by
    by_contra h
    exact disjoint_left.mp (hs h) (hd.trans (by linarith)) hu.le
  subst k
  refine ⟨?_,hd,?_⟩
  · intro k
    by_cases e : k = Sum.inr j
    · subst k
      linarith
    · exact le_of_not_gt fun hk => disjoint_left.mp (hs e)
        (show centreDistance (seamPole A k) q ≤ 16*Real.sqrt τ by linarith) hu.le
  · apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (by positivity)).mp
    rw [physicalRadiusFlatDisplacement_sq]
    exact he.2

def exactHalfFrontier (A : FiniteDoublingData c U V) (τ d r : ℝ) :=
  ∃ h : collarAtlas A τ d r, ∀ i j,
    h.source i j '' collarArc (Real.sqrt τ) = frontier (removedRegion A τ d i (.inr j)) ∧
    ∀ y ∈ halfAnnulus (Real.sqrt τ),
      (y.1 = 0 ↔ ((h.source i j y).1 : ℝ) = Real.artanh c)

theorem exactHalfFrontier_of_small {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d < 1/2 → 0 < τ → Real.sqrt τ ≤ δ →
    ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, sheetBands A τ d →
    separateShells A τ → horizontalFrontier A τ d → collarAtlas A τ d r →
    (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
    exactHalfFrontier A τ d r := by
  obtain ⟨ε,hε,H⟩ := collar_axis
  refine ⟨min (min ε r/720) (1/720),by positivity,?_⟩
  intro d τ hd hd1 ht hδ A hb hs hf h hw
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hn := critical_neck_lower hd hd1
  have hρ := Real.sqrt_pos.mpr ht
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hδ
  rw [le_div_iff₀ (by norm_num)] at hs₁
  obtain ⟨hε',hr'⟩ := le_min_iff.mp hs₁
  refine ⟨h,fun i j => ?_⟩
  let θ := A.boundaryAngle j
  let f := doublingSheets τ d A i
  have loc (q) (ha : q ∈ baseAway A (Real.sqrt τ))
      (hu : centreDistance (boundaryCylinderPoint c θ) q ≤ 15*Real.sqrt τ) :
      q ∈ collarPatch A τ r θ ∧
      let y := collarCoord c θ (outerSheet c f q)
      0 ≤ y.1 ∧ (y.1 = 0 ↔ (q.1 : ℝ) = Real.artanh c) := by
    have hl := collarLift_le_distance hn θ q
    have hx : ‖collarLift θ q‖ ≤ 360*Real.sqrt τ := by linarith
    have ht' := (norm_fst_le _).trans hx
    rw [Real.norm_eq_abs] at ht'
    change |(q.1 : ℝ)-Real.artanh c| ≤ _ at ht'
    have hq : q ∈ collarSet A (Real.sqrt τ) := ⟨ha,by linarith [abs_le.mp ht']⟩
    exact ⟨⟨hq,by linarith⟩,H hd hd1.le θ q f (by linarith) ((hw i q hq).trans_lt (by linarith))⟩
  constructor
  · refine Subset.antisymm (mapsTo_iff_image_subset.mp (h.arc_frontier ht hs i j)) ?_
    intro q hq
    obtain ⟨ha,hu,he⟩ := half_frontier_localize hc.1 hc.2 ht hb hs hf i j q hq
    obtain ⟨hp,hy,_⟩ := loc q ha hu
    let y := collarCoord c θ (outerSheet c f q)
    have hm : y ∈ collarArc (Real.sqrt τ) := ⟨hy,he⟩
    obtain ⟨hp',_,he'⟩ := h.source_spec i j (collarArc_subset hρ.le hm)
    exact ⟨y,hm,h.1.injOn i θ hp' hp he'⟩
  · intro y hy
    obtain ⟨hp,hu,he⟩ := h.source_spec i j hy
    have ha := (loc _ hp.1.1 hu).2.2
    conv_lhs => rw [← he]
    exact ha

theorem window_exactHalfFrontier {G r : ℝ} (hg : 0 < G) (hr : 0 < r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → properCutPair τ d A → sheetBands A τ d →
      separateShells A τ → collarAtlas A τ d r → exactHalfFrontier A τ d r := by
  obtain ⟨δ,hδ,H⟩ := exactHalfFrontier_of_small (U := U) (V := V) hr
  filter_upwards [baseAway_separated (U := U) (V := V) hg,waist_eventually_small hg hδ,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d b hs hd hd1 u hu τ A ha hw hp hb hsep h
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hh := b u hu A ha
  refine H hd hd1 ht (hs u hu) A hb hsep (horizontalFrontier_of_bands hc.1 hc.2 ht hp hh hb) h ?_
  intro i q hq
  have htime : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    rw [realizationCriticalHeight]
    linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  have hq' := hw q htime (hh q hq.1)
  unfold doublingSheets
  split <;> simpa only [abs_neg,one_mul] using hq'

theorem matched_exactHalfFrontier (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        exactHalfFrontier A τ d r := by
  obtain ⟨r,hr,H⟩ := matched_collarAtlas γ b
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  refine ⟨r,hr,?_⟩
  filter_upwards [H,W 1 1 one_pos one_pos,P,matched_sheet_bands γ b,matched_rimIncidence γ b,
    window_exactHalfFrontier (U := ZMod γ) (V := ZMod b)
      (half_pos (doublingSourceGamma_pos γ b)) hr] with d h w p b' m g F hF
  obtain ⟨z,hz,heq,_,_,hw,hv,ha⟩ := w F hF
  obtain ⟨u,hu,_,hh⟩ := h F hF
  obtain ⟨v,hv',_,_,hp,_⟩ := p F hF
  obtain ⟨x,hx,_,hb⟩ := b' F hF
  obtain ⟨y,hy,_,hi⟩ := m F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  have ex : x = z := Subtype.ext (hx.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  subst u v x y
  exact ⟨z,hz,heq,g _ hv _ ha hw hp hb hi.1 hh⟩

theorem genusZero_exactHalfFrontier (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      exactHalfFrontier (genusZeroNativeData b d) (genusZeroWaist b d) d r := by
  obtain ⟨r,hr,H⟩ := genusZero_collarAtlas b
  refine ⟨r,hr,?_⟩
  filter_upwards [H,genusZero_window_height b one_pos one_pos,genusZero_proper_cuts b,
    genusZero_sheet_bands b,genusZero_rimIncidence b,
    window_exactHalfFrontier (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hr]
    with d h w p hb m g
  exact g _ le_rfl _ (fun k => Fin.elim0 k) w.2.2 p.2 hb m.1 h

end SteklovLean.Realization.Finite.BridgeScale
