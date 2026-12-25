module

public import SteklovLean.Realization.Analytic.GluedForce

@[expose] public section

/-! **lem:continuity: the points of the glued sheets are not the origin.** The auxiliary factor `Ω` is smooth away from the origin. The glued sheets stay close to the critical catenoid, which lies outside the unit ball. -/
noncomputable section
open scoped Topology ContDiff NNReal
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open Jets Collar Neck
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A normal geodesic of small relative length that starts outside the unit ball does not end at the origin. -/
theorem endpoint_ne_zero : ∃ ε : ℝ, 0 < ε ∧ ∀ (p N : ExteriorAmbient) (h : ℝ), 1 ≤ ‖p‖ → ‖N‖ = 1 → |h| ≤ ε * ‖p‖ → endpoint ((p, N), h) ≠ 0 := by
  obtain ⟨ε, hε, rel⟩ := endpoint_relative
  obtain ⟨δ, C, hδ, hC, dis⟩ := endpoint_displacement
  refine ⟨min ε (min (δ / 4) (1 / (8 * C))), by positivity, fun p N h hp hN hh e => ?_⟩
  have h1 := (rel p N h hp hN (hh.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))).2.2
  rw [e, norm_zero, mul_zero, add_zero] at h1
  have h2 : |h| ≤ δ := hh.trans ((mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) h1 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h3 : |h| ≤ 1 / (2 * C) := hh.trans ((mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) h1 (norm_nonneg _) (by positivity)).trans_eq (by field_simp; norm_num))
  have h4 := dis p N h hp hN h2
  rw [e, zero_sub, norm_neg] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 hC.le
  have h6 : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  linarith

theorem annulusNormal_norm_one (t θ : ℝ) : ‖annulusNormal t θ‖ = 1 := by
  have h := annulusNormal_unit t θ
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- **The glued sheets do not meet the origin**, for all forces of the ball, on the closed sheet. -/
theorem doubling_glued_ne_zero (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∀ (hu : 0 < u) (hu1 : u < 1) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := ForceBallField.referenceData γ b d z
      ∀ (r : Bool) (r₃ : ℝ) (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (ZF : Fin γ → ℂ → ExteriorAmbient) (ZH : Fin b → ℂ → ExteriorAmbient),
        (∀ j, IsFullCollarGraph hu hu1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C (ZF j)) →
        (∀ j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C (ZH j)) → ∀ q : ℝ × ℝ, Real.artanh u ≤ q.1 →
          (∀ j, 5 / 2 * Real.sqrt τ ≤ ‖centreFlat u (centreEquiv γ b j) (referenceLift γ b d F, q)‖) →
            gluedChart (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) (fun j => annulusRadius u (sheetTau (β := b) (matchedHeights A) j))
              (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim ZF ZH) q ≠ 0 := by
  obtain ⟨ε, hε, nz⟩ := endpoint_ne_zero
  obtain ⟨ε', hε', seam⟩ := (matched_doublingFamily γ b).seam
  obtain ⟨Lw, hL, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [seam, win, bounded_sheet_shift (U := ZMod γ) (V := ZMod b) gp hL, eventually_normalized_geometry γ b le_rfl 0, eventually_matched_centres γ b,
    waist_eventually gp (root_log_small (show 0 < min (1 / 100) (min (ε' / 20) (min (1 / (4 * C)) (ε / C))) by positivity)),
    StackOuter.waist_power gp (show 0 < Real.exp (-3) / 2 by positivity) 0 10, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d seam win shift ⟨_, geo⟩ cen small power hd hd1
  change 0 < d at hd
  intro τ u hu hu1 F hF z hz A r r₃ h a B gap P v ZF ZH gF gH q hq away
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨hv, w1, w2, w3, -⟩ := win F hF z hz
  obtain ⟨sm, sl, lg⟩ := small _ hv
  change Real.sqrt τ ≤ _ at sm
  change Real.sqrt τ * |Real.log τ| ≤ _ at sl
  have pw := power _ hv
  simp only [pow_zero, one_mul] at pw
  change Real.sqrt τ * d⁻¹ ^ 10 ≤ _ at pw
  have s1 : Real.sqrt τ ≤ 1 / 100 := sm.trans (min_le_left _ _)
  have s2 : Real.sqrt τ ≤ ε' / 20 := sm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : C * Real.sqrt τ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (sm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hC.le
    rwa [show C * (1 / (4 * C)) = 1 / 4 by field_simp] at this
  have s4 : C * (τ * |Real.log τ|) ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left (sl.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hC.le
    rw [show C * (ε / C) = ε by field_simp] at h1
    refine le_trans ?_ h1
    have h2 : τ ≤ Real.sqrt τ := by nlinarith [Real.mul_self_sqrt ht.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) hC.le
  set R := 5 / 2 * Real.sqrt τ with hR
  have R0 : 0 < R := by positivity
  have Cτ : C * τ < R / 5 := by
    have : C * τ = C * Real.sqrt τ * Real.sqrt τ := by rw [mul_assoc, Real.mul_self_sqrt ht.le]
    rw [this, hR]; nlinarith
  have lh (t : ℝ) (h : Real.artanh u ≤ t) : 1 / 2 ≤ annulusRadius u t := Jets.radius_half (realizationCriticalParameter_ge_half hd1.le) hu1 h
  have L : IsLift A (referenceLift γ b d F) := referenceLift_isLift γ b hz
  have gap' := seam A _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
  have apart : CentresApart R (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) (fun j => annulusRadius u (sheetTau (β := b) (matchedHeights A) j)) :=
    (matched_marks _).apart gap' (fun j => lh _ (((matched_marks _).height j).symm ▸ (seamPole _ _).1.2)) R0 (by rw [hR]; linarith)
  have co (j) : ‖centreCoord (sheetTau (β := b) (matchedHeights A) j) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) j) (annulusRadius u (sheetTau (β := b) (matchedHeights A) j)) q‖ =
      ‖centreFlat u (centreEquiv γ b j) (referenceLift γ b d F, q)‖ := congrArg norm (matched_coord L j q)
  have ring (y y' : ℂ) (h1 : R ≤ ‖y‖) (h2 : ‖y‖ < 33 / 20 * R) (h3 : ‖y' - y‖ ≤ C * τ) : 13 / 20 * R < ‖y'‖ ∧ ‖y'‖ < 37 / 20 * R := by
    have a1 := norm_sub_norm_le y' y
    have a2 := norm_sub_norm_le y y'
    rw [norm_sub_rev] at a2
    constructor <;> linarith
  by_cases far : ∀ j, 33 / 20 * R ≤ ‖centreFlat u (centreEquiv γ b j) (referenceLift γ b d F, q)‖
  · -- the outer sheet
    rw [gluedChart_of_far (a := Real.artanh u) (fun j => annulusRadius_pos hu hu1 _) (doublingOuter_periodic A _) ?_ hq fun j => (far j).trans_eq (co j).symm]
    · have sep : poleSeparated A τ (StackOuter.cylinderPoint (Real.artanh u) q) := by
        have chord (e) : τ ≤ cylinderPoleChordSeparation (seamPole A e) (StackOuter.cylinderPoint (Real.artanh u) q) := by
          obtain ⟨e1, e2⟩ := lift_seamPole L e
          have l0 : 0 < annulusRadius u (markHeight u (referenceLift γ b d F) e) := annulusRadius_pos hu hu1 _
          have h1 := away ((centreEquiv γ b).symm e)
          rw [Equiv.apply_symm_apply] at h1
          replace h1 : R ≤ ‖centreCoord _ _ _ q‖ := h1
          rw [norm_centreCoord l0] at h1
          have h2 := holeDist_le_chord (seamPole A e) e1 e2 hq
          have h3 : annulusRadius u (markHeight u (referenceLift γ b d F) e) ≤ Real.exp 3 * d⁻¹ ^ 10 :=
            full_radius_power hd hd1 (by rw [e1]; exact (Real.artanh_nonneg hu.le).trans (seamPole A e).1.2) (by rw [e1]; exact gap'.1 e)
          have h4 : Real.sqrt τ * annulusRadius u (markHeight u (referenceLift γ b d F) e) ≤ 1 / 2 := by
            calc _ ≤ Real.sqrt τ * (Real.exp 3 * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_left h3 s.le
              _ = Real.exp 3 * (Real.sqrt τ * d⁻¹ ^ 10) := by ring
              _ ≤ Real.exp 3 * (Real.exp (-3) / 2) := mul_le_mul_of_nonneg_left pw (Real.exp_pos _).le
              _ = 1 / 2 := by rw [mul_div_assoc', ← Real.exp_add]; norm_num
          refine le_of_mul_le_mul_right ?_ l0
          have h5 := mul_le_mul_of_nonneg_left h2 l0.le
          have h6 : τ * annulusRadius u (markHeight u (referenceLift γ b d F) e) ≤ Real.sqrt τ * (1 / 2) := by
            calc _ = Real.sqrt τ * (Real.sqrt τ * annulusRadius u (markHeight u (referenceLift γ b d F) e)) := by rw [← mul_assoc, Real.mul_self_sqrt ht.le]
              _ ≤ _ := mul_le_mul_of_nonneg_left h4 s.le
          rw [hR] at h1
          nlinarith
        exact ⟨fun i => chord (.inl i), fun j => chord (.inr j)⟩
      intro e
      have h1 := shift _ hv A w1 w2 w3 (sideSheet (endSign r)) _ sep
      replace h1 : ‖doublingOuter d τ A (sideSheet (endSign r)) q‖ ≤ 2 → ‖doublingOuter d τ A (sideSheet (endSign r)) q - _‖ ≤ Real.sqrt τ / 4 := h1
      rw [e, norm_zero, zero_sub, norm_neg] at h1
      have h2 := annulusCylinderPosition_exterior hu hu1 (StackOuter.cylinderPoint (Real.artanh u) q)
      have h3 : (1 : ℝ) ≤ Real.sqrt τ / 4 := le_trans h2 (h1 (by norm_num))
      linarith
    · rintro (i | i) w w0 w1 w2
      · refine (((gF i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2) w w1 w2).trans ?_
        exact (doublingOuter_eq A _ w0).symm
      · have nn : 0 ≤ w.re := by
          have h0 : Real.artanh u ≤ Real.artanh u + w.re / annulusRadius u (Real.artanh u) := w0
          have := mul_nonneg (show 0 ≤ w.re / annulusRadius u (Real.artanh u) by linarith) (annulusRadius_pos hu hu1 (Real.artanh u)).le
          rwa [div_mul_cancel₀ _ (annulusRadius_pos hu hu1 (Real.artanh u)).ne'] at this
        have m : centreMark (Real.artanh u) (Real.Angle.toReal (A.boundaryAngle (residue b i))) (annulusRadius u (Real.artanh u)) w = markPoint u (Real.Angle.toReal (A.boundaryAngle (residue b i))) w := by
          unfold centreMark markPoint
          rw [annulusRadius_boundary hu hu1]
        refine (((gH i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2) w nn w1 w2).trans ?_
        change _ = doublingOuter d τ A _ (centreMark (Real.artanh u) (Real.Angle.toReal (A.boundaryAngle (residue b i))) (annulusRadius u (Real.artanh u)) w)
        rw [m]
        exact (doublingOuter_eq A _ (le_add_of_nonneg_right (div_nonneg nn hu.le))).symm
  · push Not at far
    obtain ⟨j, hj⟩ := far
    rw [gluedChart_near apart (j := j) (by rw [co]; linarith)]
    have hj1 := away j
    rw [← co] at hj hj1
    rcases j with i | i
    · obtain ⟨f, Φ, ξ, H, -, c2, -, c4, -, c6, -⟩ := gF i
      change ZF i _ ≠ 0
      set y := centreCoord (sheetTau (β := b) (matchedHeights A) (.inl i)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) (.inl i)) (annulusRadius u (sheetTau (β := b) (matchedHeights A) (.inl i))) q
      obtain ⟨n1, n2⟩ := ring y (Φ y) hj1 hj (c4 y)
      rw [c2 y]
      have hc := (c6 (Φ y) n1 n2).2.1
      have ht1 : Real.artanh u + 1 ≤ ((A.fullPole (residue γ i)).val.1 : ℝ) := ((geo F hF).1 i).trans_eq ((cen hd F hF z hz).1 i).symm
      have l1 := lh ((A.fullPole (residue γ i)).val.1 : ℝ) (by linarith)
      have re := (Complex.abs_re_le_norm (Φ y)).trans n2.le
      have low : Real.artanh u ≤ ((A.fullPole (residue γ i)).val.1 : ℝ) + (Φ y).re / annulusRadius u ((A.fullPole (residue γ i)).val.1 : ℝ) := by
        have l0 : 0 < annulusRadius u ((A.fullPole (residue γ i)).val.1 : ℝ) := by linarith
        have : -1 ≤ (Φ y).re / annulusRadius u ((A.fullPole (residue γ i)).val.1 : ℝ) := by
          rw [le_div_iff₀ l0]
          rw [hR] at re
          linarith [(abs_le.mp re).1]
        linarith
      have p1 := annulusPosition_norm_ge_one_of_boundary hu hu1 low (θ := (centreMark ((A.fullPole (residue γ i)).val.1 : ℝ) (Real.Angle.toReal (A.fullPole (residue γ i)).val.2) (annulusRadius u ((A.fullPole (residue γ i)).val.1 : ℝ)) (Φ y)).2)
      refine nz _ _ _ p1 (annulusNormal_norm_one _ _) (hc.trans (s4.trans ?_))
      exact le_mul_of_one_le_right hε.le p1
    · obtain ⟨f, Φ, ξ, H, -, c2, -, c4, -, c6, -⟩ := gH i
      change ZH i _ ≠ 0
      set y := centreCoord (sheetTau (β := b) (matchedHeights A) (.inr i)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) (.inr i)) (annulusRadius u (sheetTau (β := b) (matchedHeights A) (.inr i))) q
      have hy : y ∈ side true := mul_nonneg (annulusRadius_pos hu hu1 _).le (sub_nonneg.mpr hq)
      obtain ⟨n1, n2⟩ := ring y (Φ y) hj1 hj (c4 y hy).2
      rw [c2 y hy]
      have hs := (c4 y hy).1
      have hc := (c6 (Φ y) hs n1 n2).2.2.1
      have p1 := halfLength_one hu hu1 (Real.Angle.toReal (A.boundaryAngle (residue b i))) hs
      set m := halfLength u (Real.Angle.toReal (A.boundaryAngle (residue b i))) (Φ y) with hm
      have m0 : 0 < m := by linarith
      have e := endpoint_length (normalPhase u (markPoint u (Real.Angle.toReal (A.boundaryAngle (residue b i))) (Φ y))).1 (normalPhase u (markPoint u (Real.Angle.toReal (A.boundaryAngle (residue b i))) (Φ y))).2 m0 (H (Φ y) * m)
      rw [mul_div_cancel_right₀ _ m0.ne'] at e
      change endpoint ((_, m • _), H (Φ y)) ≠ 0
      rw [e]
      refine nz _ _ _ p1 (annulusNormal_norm_one _ _) ?_
      rw [abs_mul, abs_of_pos m0]
      exact mul_le_mul_of_nonneg_right (hc.trans s4) m0.le


end Steklov.Realization.Analytic
