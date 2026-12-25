module

public import SteklovLean.Realization.Analytic.DoublingCut
public import SteklovLean.Realization.Analytic.EdgeHeight
public import SteklovLean.Realization.Analytic.FullCentre
public import SteklovLean.Realization.Analytic.HalfSheetBound
public import SteklovLean.Realization.Finite.DoublingEdgeNeumann

@[expose] public section

/-! **prop:operator, the doubling near a half centre as a normal graph over the catenoid.** `half_centre_height`: in the half ring of the cut the surface of the pregluing, the plateau, its
interpolation with the outer sheet and the outer sheet, is the graph in the tube of the half centre of a function bounded by `C τ |log τ|` with three derivatives up to the edge. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic.Collar
open Jets
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ

/-- For every family of doublings: **The height of the doubling near a half centre**, for both sheets, uniformly for forces `|F| ≤ d²`. The function `g` is the plateau for `|x| ≤ 3√τ`, the interpolation of the
construction for `2√τ ≤ |x| < 4√τ` and the outer sheet from `4√τ` on. The surface is the image under the tube of the graph of `H`, the normal projection moves the points by at most `C √τ`
relative to the ring and preserves the half plane, and the height is the only one of size at most `7√τ`. -/
theorem half_centre_height_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α K₀ r₃ : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        let T := halfTube c θ
        ∃ (g : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
          (∀ w ∈ unitRing true, ‖R • w‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing true, 2 * Real.sqrt τ ≤ ‖R • w‖ → ‖R • w‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
            interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData i) sign ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing true, 4 * Real.sqrt τ ≤ ‖R • w‖ → ∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧
            T (x, doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ x)) / halfLength c θ x) = (R • w, g w)) ∧
          ContinuousOn ξ (midRing true) ∧
          (∀ x ∈ midRing true, x + ξ x ∈ unitRing true ∧ ‖ξ x‖ ≤ C * Real.sqrt τ ∧ T (R • x, H x) = (R • (x + ξ x), g (x + ξ x)) ∧
            ∀ y ∈ side true, ‖y - x‖ ≤ 1 / 10 → ∀ s : ℝ, |s| ≤ 7 * Real.sqrt τ → T (R • x, s) = (R • y, g y) → y = x + ξ x ∧ s = H x) ∧
          ContDiffOn ℝ 3 H (midRing true) ∧ (∀ j ≤ 3, ∀ x ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) x‖ ≤ C * (τ * |Real.log τ|)) ∧
          ∀ x ∈ midRing true, x.re = 0 → EdgeFlat H x := by
  obtain ⟨r₀, K, C₁, hr₀, hK, hC₁, gapring⟩ := half_gap_wide_ring_family DF (K₀ := K₀) ha ha1
  obtain ⟨C₂, hC₂, sheet⟩ := half_height_ring_family DF
  obtain ⟨r', M, hr', hM, bT⟩ := tube_bounds_half markBox_compact markBox_range
  obtain ⟨r₁, r₂, G, hr₁, hr₂, inv, bG⟩ := half_tube_inverse markBox_compact markBox_range
  choose N hN bG using bG
  obtain ⟨δ₁, hδ₁, base⟩ := half_base_graph hr₀
  have M2 := hM 2
  obtain ⟨r₅, hr₅, conormal⟩ := half_tube_conormal markBox_compact markBox_range
  obtain ⟨ε₁, hε₁, neu⟩ := doubling_plateau_neumann U W
  obtain ⟨ε₂, hε₂, seam⟩ := DF.seam
  let r := min (min r' r₅) (min (δ₁ / 2) (1 / (8 * (M 2 + 1))))
  have hr : 0 < r := by positivity
  have r2 : r ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3' : M 2 * r ≤ 1 / 8 := by
    have h : r ≤ 1 / (8 * (M 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have r3 : M 2 * r ≤ 1 := by linarith
  obtain ⟨ρ₀, C₃, hρ₀, hC₃, main⟩ := centre_height true cutWeight_smooth cutWeight_one hr hr₀ hr₁ hr₂ hM hN hK.le
  obtain ⟨δ, hδ, near⟩ := half_sheet_near markBox_compact markBox_range (show (0 : ℝ) < 1 / 4 by norm_num)
  have gp := DF.pos
  let C₀ := max C₁ C₂
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC₁
  refine ⟨C₃ * 3 + C₃ * C₀ + 1, by positivity, ?_⟩
  filter_upwards [gapring, sheet, DF.waist, DF.above, DF.centres, DF.window, DF.shells, seam, baseAway_separated (U := U) (V := W) gp, waist_eventually gp (cut_sizes hC₀.le hρ₀), waist_eventually gp (root_log_small (show 0 < min (min δ (r₂ / (8 + C₃))) (min (min (min (r / 13) (r₀ / 6)) (min (1 / (175 * (M 2 + 1))) (1 / (4 * (C₃ * C₀ + 1))))) (min (min ε₁ (ε₂ / 20)) (1 / 32))) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d gapring sheet waist above cen window shells' seam away sizes small hd hd1 A v₀ hA c τ R h i B gap hdata sign hsg θ T
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  have hlow := above A v₀ hA
  have hh (k) : ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by linarith [(abs_le.mp (cen A v₀ hA k)).2]
  have sw := window A v₀ hA
  have shells := shells' A v₀ hA
  obtain ⟨sm, sl, lg⟩ := small _ hv
  simp only [le_min_iff] at sm sl
  obtain ⟨⟨sm, smr⟩, ⟨⟨q1, q2⟩, q3, -⟩, ⟨q5, q6⟩, q7⟩ := sm
  have q4 := sl.2.1.2.2
  change ρ ≤ _ at q1 q2 q3 q5 q6 q7
  change ρ * |Real.log τ| ≤ _ at q4
  rw [le_div_iff₀ (by positivity)] at q3 q4
  change ρ ≤ δ at sm
  change ρ ≤ r₂ / (8 + C₃) at smr
  rw [le_div_iff₀ (by positivity)] at smr
  change 1 ≤ |Real.log τ| at lg
  obtain ⟨z1, z2, -, z4, z5, z6, z7⟩ := sizes _ hv
  let κ := C₀ * (τ * |Real.log τ|)
  have hκ : 0 < κ := by positivity
  change 0 < R at z1
  change R ≤ ρ₀ at z2
  change κ ≤ ρ₀ at z4
  change κ ^ 2 ≤ ρ₀ * R at z5
  change R + κ ^ 2 / R ≤ 3 * ρ at z6
  change κ ≤ ρ at z7
  have eR : R = 5 / 2 * ρ := rfl
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have hp : (c, θ) ∈ markBox := mem_markBox hd hd1 _
  obtain ⟨B', k, v, eB, mid, native, egap, jv⟩ := gapring A v₀ hA i B gap hdata
  obtain ⟨v1, v2⟩ := jv R (by rw [eR]; linarith) (by rw [eR]; linarith)
  obtain ⟨f1, f2⟩ := sheet A v₀ hA (sideSheet sign) i (5 / 4 * R) (by rw [eR]; linarith) (by rw [eR]; linarith)
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have ja : RingJets true 4 κ (fun w => sign * v (R • w)) := by
    refine (RingJets.smul (f := fun w => v (R • w)) ⟨v1, v2⟩ sign).mono ?_
    rw [hsg, one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) T0
  let Fh : ℂ → ℝ := fun x => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ x)) / halfLength c θ x
  have iG := inv _ hp
  have hT : TubeBounds true T r M := (bT _ hp).mono hr ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨o, ξ, H, so, o1, c1', c2, c3, -, c5⟩ := main T (G (c, θ)) B' (fun w => sign * v (R • w)) Fh R κ hT iG (fun n j hj y hy => bG n _ hp j hj y hy) (tube_side hT le_rfl r3 M2) (MiddleJets.of_graph mid)
    (fun x hx _ => by
      have nx := mem_ball_zero_iff.mp hx.2
      have n := (norm_fst_le _).trans_lt nx
      have t2 := tube_second hT hr M2 hx
      have t3 : ‖T (x, 0)‖ ≤ 2 * ‖((x, 0) : ℂ × ℝ)‖ := by
        have a1 := norm_le_insert' (T (x, 0)) ((x, 0) : ℂ × ℝ)
        have a2 : M 2 * ‖((x, 0) : ℂ × ℝ)‖ ≤ 1 := (mul_le_mul_of_nonneg_left nx.le M2).trans r3
        have a3 := mul_le_mul_of_nonneg_right a2 (norm_nonneg ((x, 0) : ℂ × ℝ))
        linarith only [a1, a3, t2]
      exact base d hd hd1.le (A.boundaryAngle i) B' native x hx.1.1 (n.trans_le (by linarith)) (((norm_fst_le _).trans t3).trans_lt (by linarith)))
    z1 z2 hκ z4 z5 (ja.1.of_le (by norm_num)) (fun j hj w hw => ja.2 j (by omega) w hw) f1
    (fun j hj w hw => (f2 j hj w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) T0))
  have nRw (w : ℂ) : ‖R • w‖ = 5 / 2 * ρ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg z1.le]
  have ctrl (q) (hq : q ∈ collarSet A (Real.sqrt τ)) : |doublingSheets τ d A (sideSheet sign) q| ≤ Real.sqrt τ := by
    have htime : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      rw [realizationCriticalHeight]
      linarith [hq.2, Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
    have ha' := sw q htime (away _ hv A hh q hq.1)
    rw [one_mul] at ha'
    unfold doublingSheets
    split <;> simpa only [abs_neg] using ha'
  let g : ℂ → ℝ := fun w => cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
  have side_smul {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (R • w).re := by rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg z1.le hw
  have plate (w : ℂ) (w0 : 0 ≤ w.re) (w1 : ρ < ‖R • w‖) (w4 : ‖R • w‖ < 4 * ρ) : articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) ((R • w).re, (R • w).im) = pull B' (R • w) + sign * v (R • w) := by
    have : (((R • w).re, (R • w).im) : Plane) ∈ closedBall (0 : Plane) (4 * ρ) := mem_closedBall_zero_iff.mpr ((plane_norm _).trans w4.le)
    unfold articlePregluingPlateauGraph
    rw [eB this, ← egap _ (side_smul w0) w1 w4]
    rfl
  refine ⟨g, ξ, H, fun w hw w3 => ?_, fun w hw w2 w4 χ a k' c' => ?_, fun w hw w4 => ?_, c1', fun x hx => ?_, c3, fun j hj x hx => ?_, fun x hx x0 => ?_⟩
  · -- the plateau
    change _ ≤ 3 * ρ at w3
    have w1 : ρ < ‖R • w‖ := by
      rw [nRw]; have := mul_lt_mul_of_pos_left hw.2.1 (show 0 < 5 / 2 * ρ by positivity); linarith
    have w6 : ‖w‖ ≤ 6 / 5 := by
      rw [nRw] at w3
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    rw [plate w hw.1 w1 (by linarith)]
    simp only [g, cutWeight_one w w6, sub_self, zero_mul, one_mul, add_zero]
  · -- the interpolation of the construction
    change 2 * ρ ≤ _ at w2
    change _ < 4 * ρ at w4
    have wρ : ρ < ‖R • w‖ := by linarith
    have three : interpolant χ a k' c' ρ B (gapPlane gap) (h.outerData i) sign ((R • w).re, (R • w).im) =
        articlePregluingGraphBlend (3 * ρ) (4 * ρ) (articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap)) (h.outerData i sign) ((R • w).re, (R • w).im) := by
      unfold interpolant articlePregluingThreeStageInterpolation
      refine articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ ?_
      rw [radius_sq]
      exact pow_le_pow_left₀ (by positivity) w2 2
    change interpolant χ a k' c' ρ B (gapPlane gap) (h.outerData i) sign ((R • w).re, (R • w).im) = _
    rw [three]
    unfold articlePregluingGraphBlend
    rw [plate w hw.1 wρ w4, cutWeight_scale hρ]
    change _ = cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
    rcases le_or_gt ‖w‖ (6 / 5) with h6 | h6
    · simp only [cutWeight_one w h6, sub_self, zero_mul]
    · have an : (((R • w).re, (R • w).im) : Plane) ∈ halfAnnulus ρ := by
        have e : physicalRadiusFlatDisplacement ((R • w).re, (R • w).im) = ‖R • w‖ := by rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
        refine ⟨side_smul hw.1, ?_, by rw [e]; exact w4.le⟩
        rw [e, nRw]
        have := mul_lt_mul_of_pos_left h6 (show 0 < 5 / 2 * ρ by positivity)
        linarith
      obtain ⟨q, q2, q4⟩ := near (critical_neck_lower hd hd1) ht sm h (sideSheet sign) i hp ctrl (R • w) an
      obtain ⟨-, m2, m3⟩ := halfMark_point c0 (A.boundaryAngle i) q
      have q5 : T (halfMark c (A.boundaryAngle i) q, Fh (halfMark c (A.boundaryAngle i) q)) = (R • w, h.height (sideSheet sign) i ((R • w).re, (R • w).im)) := by
        have eq1 : Fh (halfMark c (A.boundaryAngle i) q) = doublingSheets τ d A (sideSheet sign) q / halfLength c θ (halfMark c (A.boundaryAngle i) q) := by
          change doublingSheets τ d A _ (cylinderPoint _ (markPoint c (Real.Angle.toReal (A.boundaryAngle i)) _)) / _ = _
          rw [m2]
        rw [eq1]; exact q4
      have := (o1 w ⟨hw.1, by linarith, hw.2.2⟩).2 (halfMark c (A.boundaryAngle i) q) m3 (q2.trans (by rw [eR]; linarith)) (congrArg Prod.fst q5)
      rw [q5] at this
      have e : h.outerData i sign ((R • w).re, (R • w).im) = o w := this
      rw [e]
  · -- beyond the interpolation
    change 4 * ρ ≤ _ at w4
    rw [nRw] at w4
    have w8 : 8 / 5 ≤ ‖w‖ := by
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    obtain ⟨⟨x, x1, x2, x3⟩, -⟩ := o1 w ⟨hw.1, by linarith, hw.2.2⟩
    refine ⟨x, x1, x2, ?_⟩
    simp only [g, cutWeight_zero w w8, zero_mul, zero_add, sub_zero, one_mul]
    exact x3
  · obtain ⟨b1, b2, b3, b4⟩ := c2 x hx
    refine ⟨b1, b2.trans ((mul_le_mul_of_nonneg_left z6 hC₃).trans ?_), b3, fun y y0 hy s hs he => ?_⟩
    · change _ ≤ _ * ρ
      have : 0 ≤ (C₃ * C₀ + 1) * ρ := by positivity
      linarith only [this]
    change |s| ≤ 7 * ρ at hs
    have nx : ‖R • x‖ < r₂ := by
      have := mul_lt_mul_of_pos_left hx.2.2 (show 0 < 5 / 2 * ρ by positivity)
      rw [nRw]; linarith only [this, smr, hρ, mul_nonneg hρ.le hC₃]
    have mem (σ : ℝ) (hσ : |σ| < r₂) : ((R • x, σ) : ℂ × ℝ) ∈ tube true r₂ := ⟨⟨side_smul hx.1, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt nx hσ)⟩
    have m1 := mem s (hs.trans_lt (by linarith only [smr, hρ, mul_nonneg hρ.le hC₃]))
    have m2 := mem (H x) (by
      have h0 := c5 0 (by norm_num) x hx
      rw [norm_iteratedFDerivWithin_zero] at h0
      refine h0.trans_lt ((mul_le_mul_of_nonneg_left z7 hC₃).trans_lt ?_)
      linarith only [smr, hρ])
    have e1 : G (c, θ) (R • y, g y) = (R • x, s) := by rw [← he]; exact (iG.left _ m1).2.1
    have e2 := b4 y y0 hy (congrArg Prod.fst e1)
    refine ⟨e2, ?_⟩
    have e3 : T (R • x, s) = T (R • x, H x) := by rw [he, b3, ← e2]
    have e4 := congrArg (G (c, θ)) e3
    rw [(iG.left _ m1).2.1, (iG.left _ m2).2.1] at e4
    exact congrArg Prod.snd e4
  · refine (c5 j hj x hx).trans ?_
    calc C₃ * κ = C₃ * C₀ * (τ * |Real.log τ|) := by simp only [κ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) T0
  · -- the edge condition
    have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
    have κR : C₃ * κ ≤ R / 8 := by
      calc C₃ * κ = C₃ * C₀ * (ρ * |Real.log τ|) * ρ := by simp only [κ]; rw [← ρ2]; ring
        _ ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right (by linarith only [q4, show 0 ≤ ρ * |Real.log τ| by positivity]) hρ.le
        _ ≤ _ := by rw [eR]; linarith
    have uM : UniqueDiffOn ℝ (midRing true) := (side_unique true).inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    have gapS := seam A v₀ hA
    have q0 : 0 < 5 / 4 * R := by positivity
    have re_scale (y : ℂ) : (5 / 4 * R) • ((5 / 4 * R)⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ q0.ne', one_smul]
    have ringF (y : ℂ) (y0 : y ∈ side true) (y1 : 9 / 10 * R < ‖y‖) (y2 : ‖y‖ < 11 / 5 * R) : (5 / 4 * R)⁻¹ • y ∈ unitRing true := by
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ ((5 / 4 * R)⁻¹ • y).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) y0
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ q0]; linarith
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_lt_iff₀ q0]; linarith
    refine height_edge (o := o) (F := Fh) (a := fun w => pull B' (R • w) + sign * v (R • w)) (ξ := ξ) (χ := cutWeight) (EdgeMap.of_bounds hT hr M2 r3' (conormal _ hp r ((min_le_left _ _).trans (min_le_right _ _)))
      (tube_side hT le_rfl r3 M2)) z1 (by rw [eR]; linarith) (fun y hy ny => (tube_second hT hr M2 hy).trans (by
        have RM : M 2 * (70 * R) ≤ 1 := by rw [eR]; linarith only [q3, hρ]
        calc M 2 * ‖y‖ ^ 2 ≤ M 2 * (11 / 5 * R) ^ 2 := by gcongr
          _ = M 2 * (70 * R) * (121 / 1750 * R) := by ring
          _ ≤ 1 * (121 / 1750 * R) := mul_le_mul_of_nonneg_right RM (by positivity)
          _ ≤ _ := by linarith only [z1])) (cutWeight_smooth.differentiable (by simp)) ?_ cutWeight_one cutWeight_zero ?_ (fun w hw w0 w8 => ?_)
      (so.differentiableOn (by norm_num)) o1 (fun y y0 y1 y2 => ?_) (fun y y0 y1 y2 => ?_) (fun p hp => ⟨(c2 p hp).1, (c2 p hp).2.2.1⟩) (c3.differentiableOn (by norm_num)) (fun p hp => ?_)
      (fun p hp => ?_) hx x0
    · -- the weight is even
      intro w w0
      have d := (cutWeight_smooth.differentiable (by simp) w).hasFDerivAt
      have l1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt.const_add w
      have l2 : HasDerivAt (fun s : ℝ => w - (s : ℂ)) (-1) 0 := Complex.ofRealCLM.hasDerivAt.const_sub w
      have e1 : HasDerivAt (fun s : ℝ => cutWeight (w + (s : ℂ))) (fderiv ℝ cutWeight w 1) 0 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d l1 (by simp)
      have e2 : HasDerivAt (fun s : ℝ => cutWeight (w - (s : ℂ))) (fderiv ℝ cutWeight w (-1)) 0 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d l2 (by simp)
      have e3 : (fun s : ℝ => cutWeight (w - (s : ℂ))) = fun s : ℝ => cutWeight (w + (s : ℂ)) := by
        funext s
        unfold cutWeight articlePregluingRadialWeight articlePregluingRadiusSq
        simp [w0]
      rw [e3] at e2
      have := e1.unique e2
      rw [map_neg] at this
      linarith
    · have sB : ContDiffOn ℝ 1 (fun w => pull B' (R • w)) (unitRing true) := fun w hw => by
        have m : ContDiffAt ℝ ∞ (pull B') (R • w) := (MiddleJets.of_graph mid).pull_at (by
          rw [nRw]
          have := mul_lt_mul_of_pos_left hw.2.2 (show 0 < 5 / 2 * ρ by positivity)
          linarith)
        exact ((m.comp w (contDiffAt_id.const_smul R)).of_le (by simp)).contDiffWithinAt
      exact (sB.differentiableOn (by simp)).add (ja.1.differentiableOn (by norm_num))
    · -- the plateau
      have w1 : ρ < ‖R • w‖ := by
        rw [nRw]; have := mul_lt_mul_of_pos_left hw.2.1 (show 0 < 5 / 2 * ρ by positivity); linarith
      have w4 : ‖R • w‖ < 4 * ρ := by
        rw [nRw]; have := mul_lt_mul_of_pos_left w8 (show 0 < 5 / 2 * ρ by positivity); linarith
      have e : R • w = ⟨0, (R • w).im⟩ := Complex.ext (by rw [Complex.smul_re, w0, smul_zero]) rfl
      have ab : ‖R • w‖ = |(R • w).im| := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.smul_re, w0, smul_zero]; simp [Real.sqrt_sq_eq_abs]
      obtain ⟨n1, n2⟩ := edge_transfer (neu d hd hd1 τ ht q5 A hlow shells α K₀ i B gap hdata sign (R • w).im (by rw [← ab]; exact w1) (by rw [← ab]; exact w4))
      rw [← e] at n1 n2
      refine (EdgeFlat.scale z1.le ⟨_, n1.hasFDerivWithinAt, n2⟩).congr ?_ hw.1
      have cn : Continuous fun w : ℂ => ‖R • w‖ := (continuous_const_smul R).norm
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((isOpen_lt continuous_const cn).inter (isOpen_lt cn continuous_const)).mem_nhds ⟨w1, w4⟩)] with y y0 y1
      exact (plate y y0 y1.1 y1.2).symm
    · -- the outer sheet
      let φ := θ + y.im / c
      have mem : markPoint c θ y = (Real.artanh c, φ) := markPoint_edge c θ y0
      have reg := half_ring_region hd hd1 A gapS i (s := 4 * ρ) (by positivity) (by linarith) (by linarith) (y := y) y0.ge (by rw [eR] at y1; linarith) (by rw [eR] at y2; linarith)
      have rob := sheet_robin (τ := τ) (φ := φ) hd hd1.le A (sideSheet sign) fun l hl => by
        have h1 := reg.2.2 (.inr l)
        have h2 : cylinderPoint (Real.artanh c) (markPoint c θ y) = seamPole A (.inr l) := by
          rw [mem, cylinderPoint_eq (y := (Real.artanh c, φ)) (le_refl (Real.artanh c))]
          exact Prod.ext rfl hl
        have h3 : cylinderPoleChordSeparation (seamPole A (.inr l)) (cylinderPoint (Real.artanh c) (markPoint c θ y)) = 0 := by rw [cylinderPoleChordSeparation_eq_zero_iff]; exact h2
        have h4 : 4 * ρ / (6 * c) ≤ 0 := h1.trans h3.le
        have : 0 < 4 * ρ / (6 * c) := by positivity
        linarith
      refine quotient_flat c0 c1 θ (u := fun p => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) p)) y0 rob ?_
      have m := ringF y y0.ge y1 y2
      have d1 : DifferentiableWithinAt ℝ (fun w => Fh ((5 / 4 * R) • w)) (side true) ((5 / 4 * R)⁻¹ • y) :=
        (f1.differentiableOn (by norm_num) _ m).mono_of_mem_nhdsWithin (by rw [← unitRing_nhds m]; exact self_mem_nhdsWithin)
      have d2 := DifferentiableWithinAt.comp y (g := fun w => Fh ((5 / 4 * R) • w)) (f := fun y : ℂ => (5 / 4 * R)⁻¹ • y) d1
        ((differentiableWithinAt_id (𝕜 := ℝ)).const_smul (5 / 4 * R)⁻¹ : DifferentiableWithinAt ℝ (fun z : ℂ => (5 / 4 * R)⁻¹ • z) (side true) y) fun z hz => by
          change 0 ≤ ((5 / 4 * R)⁻¹ • z).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hz
      exact d2.congr (fun z _ => by simp only [comp_apply, re_scale]; rfl) (by simp only [comp_apply, re_scale]; rfl)
    · have := f2 0 (by norm_num) _ (ringF y y0 y1 y2)
      rw [norm_iteratedFDerivWithin_zero] at this
      simp only [re_scale] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) T0).trans (z7.trans ?_))
      rw [eR]; linarith
    · have := c5 0 (by norm_num) p hp
      rw [norm_iteratedFDerivWithin_zero] at this
      exact this.trans (κR.trans (by linarith))
    · have := c5 1 (by norm_num) p hp
      rw [norm_iteratedFDerivWithin_one _ (uM p hp)] at this
      exact this.trans κR

/-- **The height of the doubling near a half centre**, for both sheets, uniformly for forces `|F| ≤ d²`. The function `g` is the plateau for `|x| ≤ 3√τ`, the interpolation of the
construction for `2√τ ≤ |x| < 4√τ` and the outer sheet from `4√τ` on. The surface is the image under the tube of the graph of `H`, the normal projection moves the points by at most `C √τ`
relative to the ring and preserves the half plane, and the height is the only one of size at most `7√τ`. -/
theorem half_centre_height (γ b : ℕ) [NeZero γ] [NeZero b] {α K₀ r₃ : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (h : collarAtlas A τ d r₃) (i : ZMod b) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let θ := Real.Angle.toReal (A.boundaryAngle i)
        let T := halfTube c θ
        ∃ (g : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
          (∀ w ∈ unitRing true, ‖R • w‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing true, 2 * Real.sqrt τ ≤ ‖R • w‖ → ‖R • w‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
            interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData i) sign ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing true, 4 * Real.sqrt τ ≤ ‖R • w‖ → ∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧
            T (x, doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ x)) / halfLength c θ x) = (R • w, g w)) ∧
          ContinuousOn ξ (midRing true) ∧
          (∀ x ∈ midRing true, x + ξ x ∈ unitRing true ∧ ‖ξ x‖ ≤ C * Real.sqrt τ ∧ T (R • x, H x) = (R • (x + ξ x), g (x + ξ x)) ∧
            ∀ y ∈ side true, ‖y - x‖ ≤ 1 / 10 → ∀ s : ℝ, |s| ≤ 7 * Real.sqrt τ → T (R • x, s) = (R • y, g y) → y = x + ξ x ∧ s = H x) ∧
          ContDiffOn ℝ 3 H (midRing true) ∧ (∀ j ≤ 3, ∀ x ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) x‖ ≤ C * (τ * |Real.log τ|)) ∧
          ∀ x ∈ midRing true, x.re = 0 → EdgeFlat H x := by
  obtain ⟨C, hC, h⟩ := half_centre_height_family (matched_doublingFamily γ b) (K₀ := K₀) (r₃ := r₃) ha ha1
  exact ⟨C, hC, h.mono fun d h F hF z hz => h _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩⟩


end Steklov.Realization.Analytic.Collar
