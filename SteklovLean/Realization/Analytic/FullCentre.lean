module

public import SteklovLean.Realization.Analytic.CentreHeight
public import SteklovLean.Realization.Analytic.CutHeight
public import SteklovLean.Realization.Analytic.FullSheetBound
public import SteklovLean.Realization.Analytic.PlateauRing

@[expose] public section

/-! **prop:operator, the doubling near a full centre as a normal graph over the catenoid.** `full_centre_height`: on the ring `5/4 √τ < |x| < 5 √τ` the pregluing (plateau, interpolation
and outer sheet, the literal `fullInterpolant` of the construction between `2√τ` and `4√τ`) is the normal graph over the catenoid of a function with the bound `C τ |log τ|` in `C³`, uniformly
for forces `|F| ≤ d²`, the normal projection moves the points by at most `C √τ` relative to the ring, and the height is the only one of size at most `7√τ`. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter
namespace Steklov.Realization.Analytic.Collar
open Jets
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ

/-- The weight of the outer interpolation on the ring of the cut. -/
def cutWeight (w : ℂ) : ℝ := articlePregluingRadialWeight 3 4 ((5 / 2 : ℝ) * w.re, (5 / 2 : ℝ) * w.im)

theorem radius_sq (x : ℂ) : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; unfold articlePregluingRadiusSq; ring

theorem cutWeight_smooth : ContDiff ℝ ∞ cutWeight :=
  articlePregluingRadialWeight_contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).prodMk (contDiff_const.mul Complex.imCLM.contDiff))

theorem cutWeight_scale {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) : articlePregluingRadialWeight (3 * ρ) (4 * ρ) (((5 / 2 * ρ) • w).re, ((5 / 2 * ρ) • w).im) = cutWeight w := by
  unfold cutWeight articlePregluingRadialWeight articlePregluingRadiusSq
  congr 2
  rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  field_simp

theorem cutWeight_one (w : ℂ) (hw : ‖w‖ ≤ 6 / 5) : cutWeight w = 1 := by
  rw [← cutWeight_scale one_pos]
  refine articlePregluingRadialWeight_eq_one_of_radiusSq_le (by norm_num) (by norm_num) _ ?_
  rw [radius_sq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem cutWeight_zero (w : ℂ) (hw : 8 / 5 ≤ ‖w‖) : cutWeight w = 0 := by
  rw [← cutWeight_scale one_pos]
  refine articlePregluingRadialWeight_eq_zero_of_radiusSq_ge (by norm_num) (by norm_num) _ ?_
  rw [radius_sq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

theorem markStrip_fullMark {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p q : HalfCylinder (Real.artanh c)) : cylinderPoint (Real.artanh c) (markStrip p (fullMark p q)) = q := by
  have l0 := (annulusRadius_pos hc hc1 p.1).ne'
  have e : markStrip p (fullMark p q) = ((q.1 : ℝ), Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2) := by
    refine Prod.ext ?_ ?_
    · change (p.1 : ℝ) + annulusRadius c p.1 * (cylinderPoleCoordinates p q).1 / _ = _
      rw [mul_div_cancel_left₀ _ l0]; exact add_sub_cancel _ _
    · change Real.Angle.toReal p.2 + annulusRadius c p.1 * (cylinderPoleCoordinates p q).2 / _ = _
      rw [mul_div_cancel_left₀ _ l0]
  have h : ((Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2 : ℝ) : AddCircle (2 * Real.pi)) = q.2 := by
    rw [circle_toReal_add_coe, show ((cylinderPoleCoordinates p q).2 : AddCircle (2 * Real.pi)) = q.2 - p.2 from Real.Angle.coe_toReal _]
    abel
  rw [e, cylinderPoint_eq (y := ((q.1 : ℝ), _)) q.1.2]
  exact Prod.ext rfl h

/-- The sheet on the side `sign` of the catenoid. -/
def sideSheet (sign : ℝ) : Fin 2 := if sign < 0 then 0 else 1

theorem full_centre_height (γ b : ℕ) [NeZero γ] [NeZero b] {α K₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        let p := (A.fullPole i).val
        let T := fullTube hc hc1 p.1 (Real.Angle.toReal p.2)
        ∃ (g : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ),
          (∀ w ∈ unitRing false, ‖R • w‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign B gap ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing false, 2 * Real.sqrt τ ≤ ‖R • w‖ → ‖R • w‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k b' c' : ℝ),
            fullInterpolant χ a k b' c' (Real.sqrt τ) (curry B) gap (h.outer hc hc1 i) sign ((R • w).re, (R • w).im) = g w) ∧
          (∀ w ∈ unitRing false, 4 * Real.sqrt τ ≤ ‖R • w‖ → ∃ x : ℂ, ‖x - R • w‖ ≤ R / 10 ∧
            T (x, doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p x))) = (R • w, g w)) ∧
          ContinuousOn ξ (midRing false) ∧
          (∀ x ∈ midRing false, x + ξ x ∈ unitRing false ∧ ‖ξ x‖ ≤ C * Real.sqrt τ ∧ T (R • x, H x) = (R • (x + ξ x), g (x + ξ x)) ∧
            ∀ y : ℂ, ‖y - x‖ ≤ 1 / 10 → ∀ s : ℝ, |s| ≤ 7 * Real.sqrt τ → T (R • x, s) = (R • y, g y) → y = x + ξ x ∧ s = H x) ∧
          ContDiffOn ℝ 3 H (midRing false) ∧ ∀ j ≤ 3, ∀ x ∈ midRing false, ‖iteratedFDerivWithin ℝ j H (midRing false) x‖ ≤ C * (τ * |Real.log τ|) := by
  obtain ⟨ε₀, r₀, K, C₁, hε₀, hr₀, hK, hC₁, gapring⟩ := full_gap_wide_ring γ b (K₀ := K₀) ha ha1
  obtain ⟨C₂, hC₂, sheet⟩ := full_height_ring γ b
  obtain ⟨r', M, hr', hM, bT⟩ := tube_bounds_full
  obtain ⟨r₁, r₂, N, hr₁, hr₂, hN, inv⟩ := full_tube_inverse
  let r := min r' (min (1 / 2) ε₀)
  have hr : 0 < r := by positivity
  obtain ⟨ρ₀, C₃, hρ₀, hC₃, main⟩ := centre_height false cutWeight_smooth cutWeight_one hr hr₀ hr₁ hr₂ hM hN hK.le
  obtain ⟨δ, hδ, near⟩ := full_sheet_near (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let C₀ := max C₁ C₂
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC₁
  refine ⟨C₃ * 3 + C₃ * C₀ + 1, by positivity, ?_⟩
  filter_upwards [gapring, sheet, win, matched_centres γ b, full_centres_far 1, waist_eventually gp (cut_sizes hC₀.le hρ₀), waist_eventually gp (root_log_small (show 0 < min δ (r₂ / (8 + C₃)) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d gapring sheet win cen far sizes small hd hd1 F hF z hz c A τ R hc hc1 h i B gap hdata sign hsg p T
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨hv, _, _, _, _, _, _, _, _, _, _, _, ctrl, _⟩ := win F hF z hz
  obtain ⟨sm, _, lg⟩ := small _ hv
  obtain ⟨sm, smr⟩ := le_min_iff.mp sm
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
  have h12 : 12 ≤ annulusRadius c p.1 := far _ (cen F hF z hz i)
  obtain ⟨B', k, v, eB, mid, native, egap, jv⟩ := gapring F hF z hz i B gap hdata
  obtain ⟨v1, v2⟩ := jv R (by rw [eR]; linarith) (by rw [eR]; linarith)
  obtain ⟨f1, f2⟩ := sheet F hF z hz (sideSheet sign) i (5 / 4 * R) (by rw [eR]; linarith) (by rw [eR]; linarith)
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have ja : RingJets false 4 κ (fun w => sign * v (R • w)) := by
    refine (RingJets.smul (f := fun w => v (R • w)) ⟨v1, v2⟩ sign).mono ?_
    rw [hsg, one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) T0
  let Fh : ℂ → ℝ := fun x => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p x))
  obtain ⟨G, iG, bG⟩ := inv c hc hc1 p.1 (Real.Angle.toReal p.2) h12
  have hT := (bT c hc hc1 p.1 (Real.Angle.toReal p.2) h12).mono hr (min_le_left _ _)
  obtain ⟨o, ξ, H, -, o1, c1, c2, c3, -, c5⟩ := main T G B' (fun w => sign * v (R • w)) Fh R κ hT iG bG (fun _ _ => mem_univ _) (MiddleJets.of_graph mid)
    (fun x hx hx' => by
      have n := (norm_fst_le _).trans_lt (mem_ball_zero_iff.mp hx.2)
      exact full_base_graph hc hc1 p native h12 (n.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (n.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hx')
    z1 z2 hκ z4 z5 (ja.1.of_le (by norm_num)) (fun j hj w hw => ja.2 j (by omega) w hw) f1
    (fun j hj w hw => (f2 j hj w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) T0))
  have nRw (w : ℂ) : ‖R • w‖ = 5 / 2 * ρ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg z1.le]
  let g : ℂ → ℝ := fun w => cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
  have plate (w : ℂ) (w1 : ρ < ‖R • w‖) (w4 : ‖R • w‖ < 4 * ρ) : articlePregluingPlateauGraph sign (uncurry (curry B)) gap ((R • w).re, (R • w).im) = pull B' (R • w) + sign * v (R • w) := by
    have : (((R • w).re, (R • w).im) : Plane) ∈ closedBall (0 : Plane) (4 * ρ) := mem_closedBall_zero_iff.mpr ((plane_norm _).trans w4.le)
    unfold articlePregluingPlateauGraph
    rw [uncurry_curry, eB this, ← egap _ ⟨w1, w4, fun h => absurd h (by simp)⟩]
    rfl
  refine ⟨g, ξ, H, fun w hw w3 => ?_, fun w hw w2 w4 χ a k' b' c' => ?_, fun w hw w4 => ?_, c1, fun x hx => ?_, c3, fun j hj x hx => ?_⟩
  · -- the plateau
    change _ ≤ 3 * ρ at w3
    have w1 : ρ < ‖R • w‖ := by
      rw [nRw]; have := mul_lt_mul_of_pos_left hw.2.1 (show 0 < 5 / 2 * ρ by positivity); linarith
    have w6 : ‖w‖ ≤ 6 / 5 := by
      rw [nRw] at w3
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    have := plate w w1 (by linarith)
    rw [uncurry_curry] at this
    rw [this]
    simp only [g, cutWeight_one w w6, sub_self, zero_mul, one_mul, add_zero]
  · -- the interpolation of the construction
    change 2 * ρ ≤ _ at w2
    change _ < 4 * ρ at w4
    have wρ : ρ < ‖R • w‖ := by linarith
    have three : fullInterpolant χ a k' b' c' ρ (curry B) gap (h.outer hc hc1 i) sign ((R • w).re, (R • w).im) =
        articlePregluingGraphBlend (3 * ρ) (4 * ρ) (articlePregluingPlateauGraph sign (uncurry (curry B)) gap) (h.outer hc hc1 i sign) ((R • w).re, (R • w).im) := by
      unfold fullInterpolant articlePregluingThreeStageInterpolation
      refine articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ ?_
      rw [radius_sq]
      exact pow_le_pow_left₀ (by positivity) w2 2
    change fullInterpolant χ a k' b' c' ρ (curry B) gap (h.outer hc hc1 i) sign ((R • w).re, (R • w).im) = _
    rw [three]
    unfold articlePregluingGraphBlend
    rw [plate w wρ w4, cutWeight_scale hρ]
    change _ = cutWeight w * (pull B' (R • w) + sign * v (R • w)) + (1 - cutWeight w) * o w
    rcases le_or_gt ‖w‖ (6 / 5) with h6 | h6
    · simp only [cutWeight_one w h6, sub_self, zero_mul]
    · have an : ((R • w).re, (R • w).im) ∈ fullAnnulus ρ := by
        change articlePregluingRadiusSq ((R • w).re, (R • w).im) ∈ Icc (ρ ^ 2) ((4 * ρ) ^ 2)
        rw [radius_sq]
        exact ⟨pow_le_pow_left₀ hρ.le wρ.le 2, pow_le_pow_left₀ (norm_nonneg _) w4.le 2⟩
      obtain ⟨q, -, q2, -, q4⟩ := near hc hc1 (critical_neck_lower hd hd1) ht sm ctrl h (sideSheet sign) i h12 (R • w) an
      have eq1 : Fh (fullMark p q) = doublingSheets τ d A (sideSheet sign) q := by
        change doublingSheets τ d A _ (cylinderPoint _ (markStrip p (fullMark p q))) = _
        rw [markStrip_fullMark hc hc1]
      have q5 : T (fullMark p q, Fh (fullMark p q)) = (R • w, pull (h.graph hc hc1 (sideSheet sign) i) (R • w)) := by rw [eq1]; exact q4
      have := (o1 w ⟨hw.1, by linarith, hw.2.2⟩).2 (fullMark p q) (mem_univ _) (q2.trans (by rw [eR]; linarith)) (congrArg Prod.fst q5)
      rw [q5] at this
      have e : h.outer hc hc1 i sign ((R • w).re, (R • w).im) = o w := this
      rw [e]
  · -- beyond the interpolation
    change 4 * ρ ≤ _ at w4
    rw [nRw] at w4
    have w8 : 8 / 5 ≤ ‖w‖ := by
      by_contra hc'
      have := mul_lt_mul_of_pos_left (not_le.mp hc') (show 0 < 5 / 2 * ρ by positivity)
      linarith
    obtain ⟨⟨x, -, x2, x3⟩, -⟩ := o1 w ⟨hw.1, by linarith, hw.2.2⟩
    refine ⟨x, x2, ?_⟩
    simp only [g, cutWeight_zero w w8, zero_mul, zero_add, sub_zero, one_mul]
    exact x3
  · obtain ⟨b1, b2, b3, b4⟩ := c2 x hx
    refine ⟨b1, b2.trans ((mul_le_mul_of_nonneg_left z6 hC₃).trans ?_), b3, fun y hy s hs he => ?_⟩
    · change _ ≤ _ * ρ
      have : 0 ≤ (C₃ * C₀ + 1) * ρ := by positivity
      nlinarith
    change |s| ≤ 7 * ρ at hs
    have nx : ‖R • x‖ < r₂ := by
      have := mul_lt_mul_of_pos_left hx.2.2 (show 0 < 5 / 2 * ρ by positivity)
      rw [nRw]; nlinarith [mul_nonneg hρ.le hC₃]
    have mem (σ : ℝ) (hσ : |σ| < r₂) : ((R • x, σ) : ℂ × ℝ) ∈ tube false r₂ := ⟨⟨mem_univ _, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt nx hσ)⟩
    have m1 := mem s (hs.trans_lt (by nlinarith [mul_nonneg hρ.le hC₃]))
    have m2 := mem (H x) (by
      have h0 := c5 0 (by norm_num) x hx
      rw [norm_iteratedFDerivWithin_zero] at h0
      refine h0.trans_lt ((mul_le_mul_of_nonneg_left z7 hC₃).trans_lt ?_)
      nlinarith)
    have e1 : G (R • y, g y) = (R • x, s) := by rw [← he]; exact (iG.left _ m1).2.1
    have e2 := b4 y (mem_univ _) hy (congrArg Prod.fst e1)
    refine ⟨e2, ?_⟩
    have e3 : T (R • x, s) = T (R • x, H x) := by rw [he, b3, ← e2]
    have e4 := congrArg G e3
    rw [(iG.left _ m1).2.1, (iG.left _ m2).2.1] at e4
    exact congrArg Prod.snd e4
  · refine (c5 j hj x hx).trans ?_
    calc C₃ * κ = C₃ * C₀ * (τ * |Real.log τ|) := by simp only [κ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) T0


end Steklov.Realization.Analytic.Collar
