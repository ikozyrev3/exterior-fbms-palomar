module

public import SteklovLean.Realization.Analytic.FullCollarOnSurface

@[expose] public section

/-! **The surface determines its collar chart at a full centre.** Two profiles of the surface at a full centre agree (`full_profile_unique`), and two charts of the explicit form `IsFullCollarGraph`
agree in the ring of the cut (`full_collar_graph_unique`). Beyond the matching annulus the profile is given by points of the outer sheet; there the sheet is a Lipschitz graph in the tube of the centre,
so that at most one of its points lies over a given point of the tangent plane. -/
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

/-- Near the origin the tube is a small Lipschitz perturbation of the identity. -/
theorem tube_lipschitz {half : Bool} {T : ℂ × ℝ → ℂ × ℝ} {r ε : ℝ} {M : ℕ → ℝ} (h : TubeBounds half T r M) (hM : 0 ≤ M 2) (hε : ε ≤ r) {y y' : ℂ × ℝ} (hy : y ∈ tube half ε) (hy' : y' ∈ tube half ε) :
    ‖T y - T y' - (y - y')‖ ≤ M 2 * ε * ‖y - y'‖ := by
  have sub : tube half ε ⊆ tube half r := inter_subset_inter_right _ (ball_subset_ball hε)
  have r0 : 0 < ε := (norm_nonneg y).trans_lt (mem_ball_zero_iff.mp hy.2)
  have hr : 0 < r := r0.trans_le hε
  have u := tube_unique half r
  have z0 : (0 : ℂ × ℝ) ∈ tube half r := ⟨⟨by cases half <;> simp [side], mem_univ _⟩, mem_ball_self hr⟩
  have s1 : ContDiffOn ℝ 1 (fderivWithin ℝ T (tube half r)) (tube half r) := (contDiffOn_infty.mp h.smooth 2).fderivWithin u (by norm_num)
  have d1 (x) (hx : x ∈ tube half r) : ‖fderivWithin ℝ T (tube half r) x - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ M 2 * ‖x‖ := by
    have := (tube_convex half r).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := fderivWithin ℝ T (tube half r)) (C := M 2) (s1.differentiableOn (by norm_num)) (fun w hw => by
      rw [← norm_iteratedFDerivWithin_one _ (u w hw), norm_iteratedFDerivWithin_fderivWithin u hw]
      exact h.bound 2 2 le_rfl w hw) z0 hx
    rwa [h.deriv, sub_zero] at this
  have := (tube_convex half ε).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => T x - x) (f' := fun x => fderivWithin ℝ T (tube half r) x - ContinuousLinearMap.id ℝ (ℂ × ℝ)) (C := M 2 * ε)
    (fun x hx => (((h.smooth.differentiableOn (by simp)) x (sub hx)).hasFDerivWithinAt.mono sub).sub (hasFDerivWithinAt_id x _))
    (fun x hx => (d1 x (sub hx)).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx.2).le hM)) hy' hy
  rwa [show T y - y - (T y' - y') = T y - T y' - (y - y') by abel] at this

/-- **At most one point of a flat sheet lies over a given point of the tangent plane.** -/
theorem tube_sheet_unique {T : ℂ × ℝ → ℂ × ℝ} {r ε : ℝ} {M : ℕ → ℝ} (h : TubeBounds false T r M) (hM : 0 ≤ M 2) (hε : ε ≤ r) (small : M 2 * ε ≤ 1 / 2) {y y' : ℂ} {s s' : ℝ}
    (hy : ‖y‖ < ε) (hy' : ‖y'‖ < ε) (hs : |s| < ε) (hs' : |s'| < ε) (lip : |s - s'| ≤ ‖y - y'‖) (e : (T (y, s)).1 = (T (y', s')).1) : y = y' := by
  have m {w : ℂ} {t : ℝ} (hw : ‖w‖ < ε) (ht : |t| < ε) : ((w, t) : ℂ × ℝ) ∈ tube false ε := by
    rw [tube_false]
    exact mem_ball_zero_iff.mpr (max_lt hw ht)
  have a := tube_lipschitz h hM hε (m hy hs) (m hy' hs')
  have n : ‖((y, s) : ℂ × ℝ) - (y', s')‖ ≤ ‖y - y'‖ := max_le le_rfl lip
  have b := (norm_fst_le _).trans a
  rw [Prod.fst_sub, Prod.fst_sub, e, sub_self, zero_sub, norm_neg] at b
  change ‖y - y'‖ ≤ _ at b
  have c : M 2 * ε * ‖((y, s) : ℂ × ℝ) - (y', s')‖ ≤ 1 / 2 * ‖y - y'‖ := mul_le_mul small n (norm_nonneg _) (by norm_num)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

/-- A function with small derivative on the unit ring is Lipschitz near the points of the ring of the cut. -/
theorem ring_lipschitz {f : ℂ → ℝ} {s K : ℝ} (hs : 0 < s) (hf : ContDiffOn ℝ 3 (fun w : ℂ => f (s • w)) (unitRing false))
    (b : ∀ k ≤ 3, ∀ w ∈ unitRing false, ‖iteratedFDerivWithin ℝ k (fun w : ℂ => f (s • w)) (unitRing false) w‖ ≤ K) {x y y' : ℂ} {r : ℝ} (h1 : s / 2 + r < ‖x‖) (h2 : ‖x‖ + r < 2 * s)
    (hy : ‖y - x‖ ≤ r) (hy' : ‖y' - x‖ ≤ r) : |f y - f y'| ≤ K / s * ‖y - y'‖ ∧ |f y| ≤ K := by
  have o : IsOpen (unitRing false) := by
    have : unitRing false = {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} := by simp [unitRing, side]
    rw [this]
    exact ring_open
  have si : ‖s⁻¹‖ = s⁻¹ := Real.norm_of_nonneg (by positivity)
  have sc (y : ℂ) : s • s⁻¹ • y = y := smul_inv_smul₀ hs.ne' y
  have mem {w : ℂ} (hw : w ∈ closedBall (s⁻¹ • x) (r / s)) : w ∈ unitRing false := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have e : ‖s⁻¹ • x‖ = ‖x‖ / s := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    have a1 := norm_sub_norm_le (s⁻¹ • x) w
    have a2 := norm_sub_norm_le w (s⁻¹ • x)
    rw [norm_sub_rev] at a1
    rw [e] at a1 a2
    have t1 : 1 / 2 + r / s < ‖x‖ / s := by rw [lt_div_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']; linarith
    have t2 : ‖x‖ / s + r / s < 2 := by rw [← add_div, div_lt_iff₀ hs]; exact h2
    exact ⟨mem_univ _, by linarith, by linarith⟩
  have inb {y : ℂ} (hy : ‖y - x‖ ≤ r) : s⁻¹ • y ∈ closedBall (s⁻¹ • x) (r / s) := by
    rw [mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  constructor
  · have := (convex_closedBall (s⁻¹ • x) (r / s)).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun w : ℂ => f (s • w)) (f' := fderivWithin ℝ (fun w : ℂ => f (s • w)) (unitRing false)) (C := K)
      (fun w hw => ((hf.differentiableOn (by norm_num)) w (mem hw)).hasFDerivWithinAt.mono fun _ => mem)
      (fun w hw => by
        rw [← norm_iteratedFDerivWithin_one _ (o.uniqueDiffOn w (mem hw))]
        exact b 1 (by norm_num) w (mem hw)) (inb hy') (inb hy)
    simp only [sc] at this
    rw [← smul_sub, norm_smul, si] at this
    rw [← Real.norm_eq_abs]
    exact this.trans_eq (by ring)
  · have := b 0 (by norm_num) _ (mem (inb hy))
    rw [norm_iteratedFDerivWithin_zero] at this
    simpa only [sc, Real.norm_eq_abs] using this

/-- **The surface has only one profile at a full centre.** -/
theorem full_profile_unique (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
    let c := realizationCriticalParameter d
    let A := referenceData γ b d z
    let τ := referenceWaist γ b d
    ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (i : ZMod γ) (B gap : ℝ × ℝ → ℝ) (sign : ℝ) (f f' : ℝ × ℝ → ℝ), IsFullProfile hc hc1 h i B gap sign f → IsFullProfile hc hc1 h i B gap sign f' →
      ∀ x : ℂ, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → f (x.re, x.im) = f' (x.re, x.im) := by
  obtain ⟨r, M, hr, hM, bT⟩ := tube_bounds_full
  obtain ⟨C, hC, ring⟩ := full_height_ring γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have M2 := hM 2
  let ε := min r (1 / (2 * (M 2 + 1)))
  have hε : 0 < ε := by positivity
  have e2 : M 2 * ε ≤ 1 / 2 := by
    have : ε * (2 * (M 2 + 1)) ≤ 1 := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  filter_upwards [ring, win, matched_centres γ b, full_centres_far 1, waist_eventually gp (root_log_small (show 0 < min (ε / 6) (1 / C) by positivity)), self_mem_nhdsWithin]
    with d ring win cen far small hd F hF z hz c A τ hc hc1 h i B gap sign f f' hf hf' x x1 x2
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hv, -⟩ := win F hF z hz
  obtain ⟨sm, sl, -⟩ := small _ hv
  replace sm := sm.trans (min_le_left _ _)
  replace sl := sl.trans (min_le_right _ _)
  change Real.sqrt τ ≤ _ at sm
  change Real.sqrt τ * |Real.log τ| ≤ _ at sl
  rcases le_or_gt ‖x‖ (3 * Real.sqrt τ) with h3 | h3
  · exact (hf.1 x x1 h3).symm.trans (hf'.1 x x1 h3)
  rcases lt_or_ge ‖x‖ (4 * Real.sqrt τ) with h4 | h4
  · exact (hf.2.1 x (by linarith) h4 0 0 0 0 0).symm.trans (hf'.2.1 x (by linarith) h4 0 0 0 0 0)
  let p := (A.fullPole i).val
  have h12 : 12 ≤ annulusRadius c p.1 := far _ (cen F hF z hz i)
  obtain ⟨y, y1, y2⟩ := hf.2.2 x h4 x2
  obtain ⟨y', y1', y2'⟩ := hf'.2.2 x h4 x2
  have t := place_tube hc hc1 p y2
  have t' := place_tube hc hc1 p y2'
  let u := fun w : ℂ => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markStrip p w))
  obtain ⟨r1, r2⟩ := ring F hF z hz (sideSheet sign) i (4 * Real.sqrt τ) (by change Real.sqrt τ ≤ _; linarith) le_rfl
  have K1 : C * (τ * |Real.log τ|) ≤ Real.sqrt τ := by
    rw [le_div_iff₀ hC] at sl
    calc C * (τ * |Real.log τ|) = Real.sqrt τ * |Real.log τ| * C * Real.sqrt τ := by linear_combination (-(C * |Real.log τ|)) * Real.mul_self_sqrt ht.le
      _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right sl hρ.le
      _ = _ := one_mul _
  obtain ⟨l1, l2⟩ := ring_lipschitz (f := u) (by positivity) r1 r2 (x := x) (r := 5 / 2 * Real.sqrt τ / 10) (by linarith) (by linarith) y1 y1'
  obtain ⟨-, l3⟩ := ring_lipschitz (f := u) (by positivity) r1 r2 (x := x) (r := 5 / 2 * Real.sqrt τ / 10) (by linarith) (by linarith) y1' y1
  have ny {w : ℂ} (hw : ‖w - x‖ ≤ 5 / 2 * Real.sqrt τ / 10) : ‖w‖ < ε := by
    have := norm_sub_norm_le w x
    linarith
  have lip : |u y - u y'| ≤ ‖y - y'‖ := l1.trans (mul_le_of_le_one_left (norm_nonneg _) (by rw [div_le_one (by positivity)]; linarith))
  have eq : y = y' := tube_sheet_unique (bT c hc hc1 p.1 (Real.Angle.toReal p.2) h12) M2 (min_le_left _ _) e2 (ny y1) (ny y1') (by linarith) (by linarith) lip
    ((congrArg Prod.fst t).trans (congrArg Prod.fst t').symm)
  subst eq
  exact congrArg Prod.snd (t.symm.trans t')

/-- Near the origin the tube is injective. -/
theorem tube_injective {T : ℂ × ℝ → ℂ × ℝ} {r ε : ℝ} {M : ℕ → ℝ} (h : TubeBounds false T r M) (hM : 0 ≤ M 2) (hε : ε ≤ r) (small : M 2 * ε ≤ 1 / 2) {y y' : ℂ} {s s' : ℝ}
    (hy : ‖y‖ < ε) (hy' : ‖y'‖ < ε) (hs : |s| < ε) (hs' : |s'| < ε) (e : T (y, s) = T (y', s')) : y = y' ∧ s = s' := by
  have m {w : ℂ} {t : ℝ} (hw : ‖w‖ < ε) (ht : |t| < ε) : ((w, t) : ℂ × ℝ) ∈ tube false ε := by
    rw [tube_false]
    exact mem_ball_zero_iff.mpr (max_lt hw ht)
  have a := tube_lipschitz h hM hε (m hy hs) (m hy' hs')
  rw [e, sub_self, zero_sub, norm_neg] at a
  have c := mul_le_mul_of_nonneg_right small (norm_nonneg (((y, s) : ℂ × ℝ) - (y', s')))
  have := sub_eq_zero.mp (norm_le_zero_iff.mp (show ‖((y, s) : ℂ × ℝ) - (y', s')‖ ≤ 0 by linarith))
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The surface has only one collar chart at a full centre.** -/
theorem full_collar_graph_unique (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ C : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
    let c := realizationCriticalParameter d
    let A := referenceData γ b d z
    let τ := referenceWaist γ b d
    let R := 5 / 2 * Real.sqrt τ
    ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 → ∀ Z Z' : ℂ → ExteriorAmbient,
      IsFullCollarGraph hc hc1 h i B gap sign C Z → IsFullCollarGraph hc hc1 h i B gap sign C Z' → ∀ y : ℂ, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → Z y = Z' y := by
  obtain ⟨r, M, hr, hM, bT⟩ := tube_bounds_full
  obtain ⟨C₁, hC₁, centre⟩ := full_centre_height γ b (K₀ := K₀) ha ha1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have M2 := hM 2
  let ε := min r (1 / (2 * (M 2 + 1)))
  have hε : 0 < ε := by positivity
  have e2 : M 2 * ε ≤ 1 / 2 := by
    have : ε * (2 * (M 2 + 1)) ≤ 1 := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  filter_upwards [centre, full_profile_unique γ b, win, matched_centres γ b, full_centres_far 1, waist_eventually gp (root_log_small (show 0 < min (ε / 6) (1 / (10 * C)) by positivity)), self_mem_nhdsWithin]
    with d centre uniq win cen far small hd F hF z hz c A τ R hc hc1 h i B gap hdata sign hsg Z Z' hZ hZ' y y1 y2
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have eR : R = 5 / 2 * ρ := rfl
  have R0 : 0 < R := by positivity
  obtain ⟨hv, -⟩ := win F hF z hz
  obtain ⟨sm, sl, -⟩ := small _ hv
  have smε : ρ ≤ ε / 6 := sm.trans (min_le_left _ _)
  replace sm : ρ ≤ 1 / (10 * C) := sm.trans (min_le_right _ _)
  replace sl : ρ * |Real.log τ| ≤ 1 / (10 * C) := sl.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at sm sl
  have ρρ : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  have K1 : C * τ ≤ ρ / 10 := by rw [← ρρ]; nlinarith
  have K2 : C * (τ * |Real.log τ|) ≤ ρ / 10 := by
    calc C * (τ * |Real.log τ|) = ρ * |Real.log τ| * (10 * C) * (ρ / 10) := by rw [← ρρ]; ring
      _ ≤ 1 * (ρ / 10) := mul_le_mul_of_nonneg_right sl (by positivity)
      _ = _ := one_mul _
  let p := (A.fullPole i).val
  have h12 : 12 ≤ annulusRadius c p.1 := far _ (cen F hF z hz i)
  have bd := bT c hc hc1 p.1 (Real.Angle.toReal p.2) h12
  obtain ⟨g, ξg, Hg, g1, g2, g3, -, g4, -, -⟩ := centre F hF z hz hc hc1 h i B gap hdata sign hsg
  have scale (x : ℂ) : R • R⁻¹ • x = x := smul_inv_smul₀ R0.ne' x
  have ns (x : ℂ) : ‖R⁻¹ • x‖ = ‖x‖ / R := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have mem_unit {x : ℂ} (h1 : 5 / 4 * ρ < ‖x‖) (h2 : ‖x‖ < 5 * ρ) : R⁻¹ • x ∈ unitRing false :=
    ⟨mem_univ _, by rw [ns, lt_div_iff₀ R0]; linarith, by rw [ns, div_lt_iff₀ R0]; linarith⟩
  -- the profile of the normal form
  let G : ℝ × ℝ → ℝ := fun x => g (R⁻¹ • (⟨x.1, x.2⟩ : ℂ))
  have hG : IsFullProfile hc hc1 h i B gap sign G := by
    refine ⟨fun x x1 x2 => ?_, fun x x1 x2 χ a k b' c' => ?_, fun x x1 x2 => ?_⟩
    · have := g1 (R⁻¹ • x) (mem_unit x1 (by change _ ≤ 3 * ρ at x2; linarith)) (by rw [scale]; exact x2)
      rwa [scale] at this
    · have := g2 (R⁻¹ • x) (mem_unit (by change 2 * ρ ≤ _ at x1; linarith) (by change _ < 4 * ρ at x2; linarith)) (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a k b' c'
      rwa [scale] at this
    · obtain ⟨y, y1, y2⟩ := g3 (R⁻¹ • x) (mem_unit (by change 4 * ρ ≤ _ at x1; linarith) x2) (by rw [scale]; exact x1)
      rw [scale] at y1 y2
      exact ⟨y, y1, fullTube_space hc hc1 p y2⟩
  obtain ⟨f, Φ, ξ, H, hf, z1, z2, z3, z4, z5, -⟩ := hZ
  obtain ⟨f', Φ', ξ', H', hf', z1', z2', z3', z4', z5', -⟩ := hZ'
  -- the height is unique
  have height {f : ℝ × ℝ → ℝ} {ξ : ℂ → ℂ} {H : ℂ → ℝ} (hf : IsFullProfile hc hc1 h i B gap sign f)
      (z5 : ∀ y : ℂ, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ‖ξ y‖ ≤ C * τ ∧ |H y| ≤ C * (τ * |Real.log τ|) ∧ fullPlace hc hc1 p (articlePregluingVerticalGraphPoint f ((y + ξ y).re, (y + ξ y).im)) =
        endpoint (normalPhase c (centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y), H y))
      (y : ℂ) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : H y = Hg (R⁻¹ • y) := by
    obtain ⟨a1, a2, a3⟩ := z5 y y1 y2
    have t := place_tube hc hc1 p a3
    have n1 := norm_sub_le (y + ξ y) (ξ y)
    rw [add_sub_cancel_right] at n1
    have n2 := norm_add_le y (ξ y)
    have v1 : 5 / 4 * ρ < ‖y + ξ y‖ := by linarith
    have v2 : ‖y + ξ y‖ < 5 * ρ := by linarith
    have ef : pull f (y + ξ y) = g (R⁻¹ • (y + ξ y)) := uniq F hF z hz hc hc1 h i B gap sign f G hf hG _ v1 v2
    refine ((g4 (R⁻¹ • y) ⟨mem_univ _, by rw [ns, lt_div_iff₀ R0]; exact y1, by rw [ns, div_lt_iff₀ R0]; exact y2⟩).2.2.2 (R⁻¹ • (y + ξ y)) ?_ (H y) ?_ ?_).2
    · rw [← smul_sub, add_sub_cancel_left, ns, div_le_iff₀ R0]
      linarith
    · change _ ≤ 7 * ρ
      linarith
    · rw [scale, scale, ← ef]
      exact t
  have eH (y : ℂ) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : H y = H' y := (height hf z5 y y1 y2).trans (height hf' z5' y y1 y2).symm
  have near {Φ : ℂ → ℂ} (z3 : ∀ y, ‖Φ y - y‖ ≤ C * τ) {y : ℂ} (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : 13 / 20 * R < ‖Φ y‖ ∧ ‖Φ y‖ < 37 / 20 * R := by
    have a := norm_sub_norm_le y (Φ y)
    have a' := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at a
    have := z3 y
    constructor <;> linarith
  -- the cut
  have cut (x : ℂ) (hx : ‖x‖ = R) : Φ x = Φ' x := by
    obtain ⟨a1, a2⟩ := near z3 (y := x) (by rw [hx]; linarith) (by rw [hx]; linarith)
    obtain ⟨b1, b2⟩ := near z3' (y := x) (by rw [hx]; linarith) (by rw [hx]; linarith)
    have t := place_tube hc hc1 p (z4 x hx)
    have t' := place_tube hc hc1 p (z4' x hx)
    have ef : pull f x = pull f' x := uniq F hF z hz hc hc1 h i B gap sign f f' hf hf' x (by change _ * ρ < _; rw [hx]; linarith) (by change _ < _ * ρ; rw [hx]; linarith)
    have h1 := (z5 _ a1 a2).2.1
    have h2 := (z5' _ b1 b2).2.1
    exact (tube_injective bd M2 (min_le_left _ _) e2 (by linarith) (by linarith) (by linarith) (by linarith) (t.trans (ef ▸ t'.symm))).1
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at y1
    linarith
  have eΦ : Φ y = Φ' y := by
    rw [z2 y y0, z2' y y0, cut (R • dir y) (by rw [norm_smul, norm_dir y0, mul_one, Real.norm_of_nonneg R0.le])]
  obtain ⟨a1, a2⟩ := near z3 y1 y2
  rw [z1, z1', ← eΦ, eH _ a1 a2]


end Steklov.Realization.Analytic
