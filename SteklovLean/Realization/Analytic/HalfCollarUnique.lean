module

public import SteklovLean.Realization.Analytic.FullCollarUnique

@[expose] public section

/-! **The surface determines its collar chart at a half centre** (`half_profile_unique`, `half_collar_graph_unique`). The proofs are those at the full centres on the closed half plane, with the tube of the
free boundary mark. -/
noncomputable section
open Filter Set Metric Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Interface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Near the origin the tube is injective and a flat sheet has at most one point over a given point, on the closed half plane or the plane. -/
theorem tube_unique_side {half : Bool} {T : ℂ × ℝ → ℂ × ℝ} {r ε : ℝ} {M : ℕ → ℝ} (h : TubeBounds half T r M) (hM : 0 ≤ M 2) (hε : ε ≤ r) (small : M 2 * ε ≤ 1 / 2) {y y' : ℂ} {s s' : ℝ}
    (hy : y ∈ side half) (hy' : y' ∈ side half) (ny : ‖y‖ < ε) (ny' : ‖y'‖ < ε) (hs : |s| < ε) (hs' : |s'| < ε) :
    (|s - s'| ≤ ‖y - y'‖ → (T (y, s)).1 = (T (y', s')).1 → y = y') ∧ (T (y, s) = T (y', s') → y = y' ∧ s = s') := by
  have m {w : ℂ} {t : ℝ} (hw : w ∈ side half) (nw : ‖w‖ < ε) (ht : |t| < ε) : ((w, t) : ℂ × ℝ) ∈ tube half ε := ⟨⟨hw, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt nw ht)⟩
  have a := tube_lipschitz h hM hε (m hy ny hs) (m hy' ny' hs')
  refine ⟨fun lip e => ?_, fun e => ?_⟩
  · have n : ‖((y, s) : ℂ × ℝ) - (y', s')‖ ≤ ‖y - y'‖ := max_le le_rfl lip
    have b := (norm_fst_le _).trans a
    rw [Prod.fst_sub, Prod.fst_sub, e, sub_self, zero_sub, norm_neg] at b
    change ‖y - y'‖ ≤ _ at b
    have c : M 2 * ε * ‖((y, s) : ℂ × ℝ) - (y', s')‖ ≤ 1 / 2 * ‖y - y'‖ := mul_le_mul small n (norm_nonneg _) (by norm_num)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  · rw [e, sub_self, zero_sub, norm_neg] at a
    have c := mul_le_mul_of_nonneg_right small (norm_nonneg (((y, s) : ℂ × ℝ) - (y', s')))
    have := sub_eq_zero.mp (norm_le_zero_iff.mp (show ‖((y, s) : ℂ × ℝ) - (y', s')‖ ≤ 0 by linarith))
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem side_real_smul {half : Bool} {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ side half) : r • z ∈ side half := by
  rw [Complex.real_smul]
  exact side_smul hr hz

/-- A function with small jets on the half ring is Lipschitz near the points of the ring of the cut. -/
theorem ring_lipschitz_side {half : Bool} {f : ℂ → ℝ} {s K : ℝ} (hs : 0 < s) (hf : RingJets half 3 K fun w : ℂ => f (s • w)) {x y y' : ℂ} {r : ℝ} (h1 : s / 2 + r < ‖x‖) (h2 : ‖x‖ + r < 2 * s)
    (sy : y ∈ side half) (sy' : y' ∈ side half) (hy : ‖y - x‖ ≤ r) (hy' : ‖y' - x‖ ≤ r) : |f y - f y'| ≤ K / s * ‖y - y'‖ ∧ |f y| ≤ K := by
  obtain ⟨hf, b⟩ := hf
  have si : ‖s⁻¹‖ = s⁻¹ := Real.norm_of_nonneg (by positivity)
  have sc (y : ℂ) : s • s⁻¹ • y = y := smul_inv_smul₀ hs.ne' y
  have mem {w : ℂ} (hw : w ∈ side half ∩ closedBall (s⁻¹ • x) (r / s)) : w ∈ unitRing half := by
    obtain ⟨sw, hw⟩ := hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have e : ‖s⁻¹ • x‖ = ‖x‖ / s := by rw [norm_smul, si]; ring
    have a1 := norm_sub_norm_le (s⁻¹ • x) w
    have a2 := norm_sub_norm_le w (s⁻¹ • x)
    rw [norm_sub_rev] at a1
    rw [e] at a1 a2
    have t1 : 1 / 2 + r / s < ‖x‖ / s := by rw [lt_div_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']; linarith
    have t2 : ‖x‖ / s + r / s < 2 := by rw [← add_div, div_lt_iff₀ hs]; exact h2
    exact ⟨sw, by linarith, by linarith⟩
  have inb {y : ℂ} (sy : y ∈ side half) (hy : ‖y - x‖ ≤ r) : s⁻¹ • y ∈ side half ∩ closedBall (s⁻¹ • x) (r / s) := by
    refine ⟨side_real_smul (by positivity) sy, ?_⟩
    rw [mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, si, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  constructor
  · have := ((side_convex half).inter (convex_closedBall (s⁻¹ • x) (r / s))).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun w : ℂ => f (s • w)) (f' := fderivWithin ℝ (fun w : ℂ => f (s • w)) (unitRing half)) (C := K)
      (fun w hw => ((hf.differentiableOn (by norm_num)) w (mem hw)).hasFDerivWithinAt.mono fun _ => mem)
      (fun w hw => by
        rw [← norm_iteratedFDerivWithin_one _ (unitRing_unique half w (mem hw))]
        exact b 1 (by norm_num) w (mem hw)) (inb sy' hy') (inb sy hy)
    simp only [sc] at this
    rw [← smul_sub, norm_smul, si] at this
    rw [← Real.norm_eq_abs]
    exact this.trans_eq (by ring)
  · have := b 0 (by norm_num) _ (mem (inb sy hy))
    rw [norm_iteratedFDerivWithin_zero] at this
    simpa only [sc, Real.norm_eq_abs] using this

/-- The point of the outer sheet on the normal, in the parameter of `halfPhase`. -/
theorem halfPhase_sheet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) {y : ℂ} (hy : y ∈ side true) (t : ℝ) : endpoint (halfPhase c θ y, t / Collar.halfLength c θ y) = endpoint (normalPhase c (markPoint c θ y), t) :=
  endpoint_length _ _ (zero_lt_one.trans_le (halfLength_one hc hc1 θ hy)) t

/-- **The surface has only one profile at a half centre.** -/
theorem half_profile_unique (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
    let A := referenceData γ b d z
    let τ := referenceWaist γ b d
    ∀ (r₃ : ℝ) (h : collarAtlas A τ d r₃) (i : ZMod b) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (sign : ℝ) (f f' : ℝ × ℝ → ℝ), IsHalfProfile h i B gap sign f → IsHalfProfile h i B gap sign f' →
      ∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → f (x.re, x.im) = f' (x.re, x.im) := by
  obtain ⟨r, M, hr, hM, bT⟩ := tube_bounds_half markBox_compact markBox_range
  obtain ⟨C, hC, ring⟩ := half_height_ring γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have M2 := hM 2
  let ε := min r (1 / (2 * (M 2 + 1)))
  have hε : 0 < ε := by positivity
  have e2 : M 2 * ε ≤ 1 / 2 := by
    have : ε * (2 * (M 2 + 1)) ≤ 1 := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  filter_upwards [ring, win, waist_eventually gp (root_log_small (show 0 < min (min (ε / 6) (1 / 10)) (1 / C) by positivity)), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d ring win small hd hd1 F hF z hz A τ r₃ h i B gap sign f f' hf hf' x x0 x1 x2
  change 0 < d at hd
  let c := realizationCriticalParameter d
  obtain ⟨hc, hc1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hv, -⟩ := win F hF z hz
  obtain ⟨sm, sl, -⟩ := small _ hv
  have sm1 := sm.trans ((min_le_left _ _).trans (min_le_right _ _))
  replace sm := sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  replace sl := sl.trans (min_le_right _ _)
  change Real.sqrt τ ≤ _ at sm sm1
  change Real.sqrt τ * |Real.log τ| ≤ _ at sl
  rcases le_or_gt ‖x‖ (3 * Real.sqrt τ) with h3 | h3
  · exact (hf.1 x x0 x1 h3).symm.trans (hf'.1 x x0 x1 h3)
  rcases lt_or_ge ‖x‖ (4 * Real.sqrt τ) with h4 | h4
  · exact (hf.2.1 x x0 (by linarith) h4 0 0 0 0).symm.trans (hf'.2.1 x x0 (by linarith) h4 0 0 0 0)
  let θ := Real.Angle.toReal (A.boundaryAngle i)
  obtain ⟨y, sy, y1, y2⟩ := hf.2.2 x x0 h4 x2
  obtain ⟨y', sy', y1', y2'⟩ := hf'.2.2 x x0 h4 x2
  have nx : ‖x‖ ≤ 1 / 2 := by linarith
  have t := half_place_tube nx (y2.trans (halfPhase_sheet hc hc1 θ sy _).symm)
  have t' := half_place_tube nx (y2'.trans (halfPhase_sheet hc hc1 θ sy' _).symm)
  let u := fun w : ℂ => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c θ w)) / Collar.halfLength c θ w
  have r1 := ring F hF z hz (sideSheet sign) i (4 * Real.sqrt τ) (by change Real.sqrt τ ≤ _; linarith) le_rfl
  have K1 : C * (τ * |Real.log τ|) ≤ Real.sqrt τ := by
    rw [le_div_iff₀ hC] at sl
    calc C * (τ * |Real.log τ|) = Real.sqrt τ * |Real.log τ| * C * Real.sqrt τ := by linear_combination (-(C * |Real.log τ|)) * Real.mul_self_sqrt ht.le
      _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right sl hρ.le
      _ = _ := one_mul _
  obtain ⟨l1, l2⟩ := ring_lipschitz_side (f := u) (by positivity) r1 (x := x) (r := 5 / 2 * Real.sqrt τ / 10) (by linarith) (by linarith) sy sy' y1 y1'
  obtain ⟨-, l3⟩ := ring_lipschitz_side (f := u) (by positivity) r1 (x := x) (r := 5 / 2 * Real.sqrt τ / 10) (by linarith) (by linarith) sy' sy y1' y1
  have ny {w : ℂ} (hw : ‖w - x‖ ≤ 5 / 2 * Real.sqrt τ / 10) : ‖w‖ < ε := by
    have := norm_sub_norm_le w x
    linarith
  have lip : |u y - u y'| ≤ ‖y - y'‖ := l1.trans (mul_le_of_le_one_left (norm_nonneg _) (by rw [div_le_one (by positivity)]; linarith))
  have eq : y = y' := (tube_unique_side (bT _ (mem_markBox hd hd1 (A.boundaryAngle i))) M2 (min_le_left _ _) e2 sy sy' (ny y1) (ny y1') (by linarith) (by linarith)).1 lip
    ((congrArg Prod.fst t).trans (congrArg Prod.fst t').symm)
  subst eq
  exact congrArg Prod.snd (t.symm.trans t')

/-- **The surface has only one collar chart at a half centre.** -/
theorem half_collar_graph_unique (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ r₃ C : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
    let A := referenceData γ b d z
    let τ := referenceWaist γ b d
    let R := 5 / 2 * Real.sqrt τ
    ∀ (h : collarAtlas A τ d r₃) (i : ZMod b) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 → ∀ Z Z' : ℂ → ExteriorAmbient,
      IsHalfCollarGraph h i B gap sign C Z → IsHalfCollarGraph h i B gap sign C Z' → ∀ y ∈ side true, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → Z y = Z' y := by
  obtain ⟨r, M, hr, hM, bT⟩ := tube_bounds_half markBox_compact markBox_range
  obtain ⟨C₁, hC₁, centre⟩ := half_centre_height γ b (K₀ := K₀) (r₃ := r₃) ha ha1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have M2 := hM 2
  let ε := min r (1 / (2 * (M 2 + 1)))
  have hε : 0 < ε := by positivity
  have e2 : M 2 * ε ≤ 1 / 2 := by
    have : ε * (2 * (M 2 + 1)) ≤ 1 := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  filter_upwards [centre, half_profile_unique γ b, win, waist_eventually gp (root_log_small (show 0 < min (min (ε / 6) (1 / 10)) (1 / (10 * C)) by positivity)), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d centre uniq win small hd hd1 F hF z hz A τ R h i B gap hdata sign hsg Z Z' hZ hZ' y sy y1 y2
  change 0 < d at hd
  let c := realizationCriticalParameter d
  obtain ⟨hc, hc1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have eR : R = 5 / 2 * ρ := rfl
  have R0 : 0 < R := by positivity
  obtain ⟨hv, -⟩ := win F hF z hz
  obtain ⟨sm, sl, -⟩ := small _ hv
  have smε : ρ ≤ ε / 6 := sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sm1 : ρ ≤ 1 / 10 := sm.trans ((min_le_left _ _).trans (min_le_right _ _))
  replace sm : ρ ≤ 1 / (10 * C) := sm.trans (min_le_right _ _)
  replace sl : ρ * |Real.log τ| ≤ 1 / (10 * C) := sl.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at sm sl
  have ρρ : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  have K1 : C * τ ≤ ρ / 10 := by rw [← ρρ]; nlinarith
  have K2 : C * (τ * |Real.log τ|) ≤ ρ / 10 := by
    calc C * (τ * |Real.log τ|) = ρ * |Real.log τ| * (10 * C) * (ρ / 10) := by rw [← ρρ]; ring
      _ ≤ 1 * (ρ / 10) := mul_le_mul_of_nonneg_right sl (by positivity)
      _ = _ := one_mul _
  let θ := Real.Angle.toReal (A.boundaryAngle i)
  have bd := bT _ (mem_markBox hd hd1 (A.boundaryAngle i))
  obtain ⟨g, ξg, Hg, g1, g2, g3, -, g4, -, -, -⟩ := centre F hF z hz h i B gap hdata sign hsg
  have scale (x : ℂ) : R • R⁻¹ • x = x := smul_inv_smul₀ R0.ne' x
  have ns (x : ℂ) : ‖R⁻¹ • x‖ = ‖x‖ / R := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have sR {x : ℂ} (hx : x ∈ side true) : R⁻¹ • x ∈ side true := side_real_smul (by positivity) hx
  have mem_unit {x : ℂ} (hx : x ∈ side true) (h1 : 5 / 4 * ρ < ‖x‖) (h2 : ‖x‖ < 5 * ρ) : R⁻¹ • x ∈ unitRing true :=
    ⟨sR hx, by rw [ns, lt_div_iff₀ R0]; linarith, by rw [ns, div_lt_iff₀ R0]; linarith⟩
  let G : ℝ × ℝ → ℝ := fun x => g (R⁻¹ • (⟨x.1, x.2⟩ : ℂ))
  have hG : IsHalfProfile h i B gap sign G := by
    refine ⟨fun x x0 x1 x2 => ?_, fun x x0 x1 x2 χ a k c' => ?_, fun x x0 x1 x2 => ?_⟩
    · have := g1 (R⁻¹ • x) (mem_unit x0 x1 (by change _ ≤ 3 * ρ at x2; linarith)) (by rw [scale]; exact x2)
      rwa [scale] at this
    · have := g2 (R⁻¹ • x) (mem_unit x0 (by change 2 * ρ ≤ _ at x1; linarith) (by change _ < 4 * ρ at x2; linarith)) (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a k c'
      rwa [scale] at this
    · obtain ⟨y, sy, y1, y2⟩ := g3 (R⁻¹ • x) (mem_unit x0 (by change 4 * ρ ≤ _ at x1; linarith) x2) (by rw [scale]; exact x1)
      rw [scale] at y1 y2
      have nx : x ≠ 0 := by
        rintro rfl
        rw [norm_zero] at x1
        change 4 * ρ ≤ 0 at x1
        linarith
      exact ⟨y, sy, y1, (halfTube_space (f := G) nx y2).trans (halfPhase_sheet hc hc1 θ sy _)⟩
  obtain ⟨f, Φ, ξ, H, hf, z1, z2, z3, z4, z5, -⟩ := hZ
  obtain ⟨f', Φ', ξ', H', hf', z1', z2', z3', z4', z5', -⟩ := hZ'
  have height {f : ℝ × ℝ → ℝ} {ξ : ℂ → ℂ} {H : ℂ → ℝ} (hf : IsHalfProfile h i B gap sign f)
      (z5 : ∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → y + ξ y ∈ side true ∧ ‖ξ y‖ ≤ C * τ ∧ |H y| ≤ C * (τ * |Real.log τ|) ∧
        halfFrame c (A.boundaryAngle i) (sphereChart (articlePregluingVerticalGraphPoint f ((y + ξ y).re, (y + ξ y).im))) = endpoint (halfPhase c θ y, H y))
      (y : ℂ) (sy : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : H y = Hg (R⁻¹ • y) := by
    obtain ⟨a0, a1, a2, a3⟩ := z5 y sy y1 y2
    have n1 := norm_sub_le (y + ξ y) (ξ y)
    rw [add_sub_cancel_right] at n1
    have n2 := norm_add_le y (ξ y)
    have v1 : 5 / 4 * ρ < ‖y + ξ y‖ := by linarith
    have v2 : ‖y + ξ y‖ < 5 * ρ := by linarith
    have t := half_place_tube (by linarith) a3
    have ef : pull f (y + ξ y) = g (R⁻¹ • (y + ξ y)) := uniq F hF z hz r₃ h i B gap sign f G hf hG _ a0 v1 v2
    refine ((g4 (R⁻¹ • y) ⟨sR sy, by rw [ns, lt_div_iff₀ R0]; exact y1, by rw [ns, div_lt_iff₀ R0]; exact y2⟩).2.2.2 (R⁻¹ • (y + ξ y)) (sR a0) ?_ (H y) ?_ ?_).2
    · rw [← smul_sub, add_sub_cancel_left, ns, div_le_iff₀ R0]
      linarith
    · change _ ≤ 7 * ρ
      linarith
    · rw [scale, scale, ← ef]
      exact t
  have eH (y : ℂ) (sy : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : H y = H' y := (height hf z5 y sy y1 y2).trans (height hf' z5' y sy y1 y2).symm
  have near {Φ : ℂ → ℂ} (z3 : ∀ y ∈ side true, Φ y ∈ side true ∧ ‖Φ y - y‖ ≤ C * τ) {y : ℂ} (sy : y ∈ side true) (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : 13 / 20 * R < ‖Φ y‖ ∧ ‖Φ y‖ < 37 / 20 * R := by
    have a := norm_sub_norm_le y (Φ y)
    have a' := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at a
    have := (z3 y sy).2
    constructor <;> linarith
  have cut (x : ℂ) (sx : x ∈ side true) (hx : ‖x‖ = R) : Φ x = Φ' x := by
    obtain ⟨a1, a2⟩ := near z3 sx (by rw [hx]; linarith) (by rw [hx]; linarith)
    obtain ⟨b1, b2⟩ := near z3' sx (by rw [hx]; linarith) (by rw [hx]; linarith)
    have s1 := (z3 x sx).1
    have s2 := (z3' x sx).1
    have t := half_place_tube (by rw [hx]; linarith) (z4 x sx hx)
    have t' := half_place_tube (by rw [hx]; linarith) (z4' x sx hx)
    have ef : pull f x = pull f' x := uniq F hF z hz r₃ h i B gap sign f f' hf hf' x sx (by change _ * ρ < _; rw [hx]; linarith) (by change _ < _ * ρ; rw [hx]; linarith)
    have h1 := (z5 _ s1 a1 a2).2.2.1
    have h2 := (z5' _ s2 b1 b2).2.2.1
    exact ((tube_unique_side bd M2 (min_le_left _ _) e2 s1 s2 (by linarith) (by linarith) (by linarith) (by linarith)).2 (t.trans (ef ▸ t'.symm))).1
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at y1
    linarith
  have eΦ : Φ y = Φ' y := by
    rw [z2 y y0, z2' y y0, cut (R • dir y) (side_real_smul R0.le (side_real_smul (inv_nonneg.mpr (norm_nonneg _)) sy)) (by rw [norm_smul, norm_dir y0, mul_one, Real.norm_of_nonneg R0.le])]
  obtain ⟨a1, a2⟩ := near z3 sy y1 y2
  rw [z1 y sy, z1' y sy, ← eΦ, eH _ (z3 y sy).1 a1 a2]


end Steklov.Realization.Analytic
