module

public import SteklovLean.Realization.Analytic.HalfProfile
public import SteklovLean.Realization.Analytic.HalfRotation
public import SteklovLean.Realization.Analytic.TubeForce

@[expose] public section

/-! **lem:continuity: the height of the doubling over the catenoid at the boundary marks and the force.** As `TubeForce`, on the closed half plane: the point of the half plane over which the surface lies on the
normal at `y`, and its height, are locally functions of the finite data and `y` with six derivatives, up to the straight edge. The height is the parameter of `halfPhase`. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter (cylinderPoint)
open Collar
open Jets (midRing)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- One radius on which the tubes of the boundary marks are smooth, do not depend on the angle, have a differential close to the identity on the half plane, and do not contract distances by more than a factor `2`. -/
theorem half_tube_radius : ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 3 / 4 →
    (∀ v : ℂ × ℝ, ‖v‖ < r → ContDiffAt ℝ ∞ (halfTube c 0) v ∧ ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => endpoint (halfPhase c 0 y.1, y.2)) v) ∧
    (∀ (θ : ℝ) (v : ℂ × ℝ), ‖v‖ < r → endpoint (halfPhase c θ v.1, v.2) = turn θ (endpoint (halfPhase c 0 v.1, v.2)) ∧ halfTube c θ v = halfTube c 0 v) ∧
    (∀ v : ℂ × ℝ, 0 ≤ v.1.re → ‖v‖ < r → ‖fderiv ℝ (halfTube c 0) v - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ 1 / 2) ∧
    ∀ v w : ℂ × ℝ, 0 ≤ v.1.re → 0 ≤ w.1.re → ‖v‖ < r → ‖w‖ < r → ‖v - w‖ ≤ 2 * ‖halfTube c 0 v - halfTube c 0 w‖ := by
  obtain ⟨r₁, h₁, tn⟩ := half_tube_turn
  obtain ⟨r₂, M, h₂, hM, b⟩ := tube_bounds_half markBox_compact markBox_range
  have m2 := hM 2
  let r := min (min r₁ r₂) (1 / (2 * (M 2 + 1)))
  have hr : 0 < r := by positivity
  refine ⟨r, hr, fun c c1 c2 => ?_⟩
  obtain ⟨t1, t2⟩ := tn c c1 c2
  have r1 {v : ℂ × ℝ} (hv : ‖v‖ < r) : ‖v‖ < r₁ := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have r2 {v : ℂ × ℝ} (hv : ‖v‖ < r) : ‖v‖ < r₂ := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have dv (v : ℂ × ℝ) (v0 : 0 ≤ v.1.re) (hv : ‖v‖ < r) : ‖fderiv ℝ (halfTube c 0) v - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ 1 / 2 := by
    have m : v ∈ tube true r₂ := ⟨⟨v0, mem_univ _⟩, mem_ball_zero_iff.mpr (r2 hv)⟩
    have h := tube_deriv (b (c, 0) ⟨⟨c1, c2⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩) h₂ m
    rw [((t1 v (r1 hv)).1.differentiableAt (by simp)).fderivWithin (tube_unique true r₂ v m)] at h
    refine h.trans ?_
    calc M 2 * ‖v‖ ≤ M 2 * (1 / (2 * (M 2 + 1))) := mul_le_mul_of_nonneg_left (hv.le.trans (min_le_right _ _)) m2
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  refine ⟨fun v hv => t1 v (r1 hv), fun θ v hv => t2 θ v (r1 hv), dv, fun v w v0 w0 hv hw => ?_⟩
  have h := (tube_convex true r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun v => halfTube c 0 v - v)
    (f' := fun v => fderiv ℝ (halfTube c 0) v - ContinuousLinearMap.id ℝ (ℂ × ℝ))
    (fun x hx => (((t1 x (r1 (mem_ball_zero_iff.mp hx.2))).1.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id x)).hasFDerivWithinAt) (fun x hx => dv x hx.1.1 (mem_ball_zero_iff.mp hx.2))
    (show w ∈ tube true r from ⟨⟨w0, mem_univ _⟩, mem_ball_zero_iff.mpr hw⟩) (show v ∈ tube true r from ⟨⟨v0, mem_univ _⟩, mem_ball_zero_iff.mpr hv⟩)
  have e : v - w = (halfTube c 0 v - halfTube c 0 w) - ((halfTube c 0 v - v) - (halfTube c 0 w - w)) := by abel
  have h2 := norm_sub_le (halfTube c 0 v - halfTube c 0 w) ((halfTube c 0 v - v) - (halfTube c 0 w - w))
  rw [← e] at h2
  linarith

/-- As `IsFullHeight`, at a boundary mark: the points `y` and `X y` lie in the closed half plane, and `H y` is the parameter on the normal `halfPhase` at `y`. -/
structure IsHalfHeight (c θ τ : ℝ) (f : ℝ × ℝ → ℝ) (X : ℂ → ℂ) (H : ℂ → ℝ) : Prop where
  near : ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → 0 ≤ (X y).re ∧ ‖X y - y‖ ≤ 5 / 2 * Real.sqrt τ / 200 ∧ |H y| ≤ Real.sqrt τ
  point : ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → halfTube c θ (y, H y) = (X y, f ((X y).re, (X y).im))
  unique : ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ∀ (x : ℂ) (s : ℝ), 0 ≤ x.re → ‖x - y‖ ≤ 5 / 2 * Real.sqrt τ / 10 → |s| ≤ 7 * Real.sqrt τ →
    halfTube c θ (y, s) = (x, f (x.re, x.im)) → x = X y ∧ s = H y
  smooth : ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ContDiffWithinAt ℝ 3 H (side true) y

/-- For small `d`, every force of the ball, every boundary mark and both sides the surface has a profile and a height. -/
theorem doubling_half_height_exists (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ r₃ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → let A := ForceBallField.referenceData γ b d z
        ∀ (h : collarAtlas A (referenceWaist γ b d) d r₃) (j : ZMod b) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A (referenceWaist γ b d) d α₀ K₀ j B gap → ∀ sign : ℝ, |sign| = 1 →
          ∃ (f : ℝ × ℝ → ℝ) (X : ℂ → ℂ) (H : ℂ → ℝ), IsHalfProfile h j B gap sign f ∧ IsHalfHeight (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle j)) (referenceWaist γ b d) f X H := by
  obtain ⟨C, hC, centre⟩ := half_centre_height_family (matched_doublingFamily γ b) (K₀ := K₀) (r₃ := r₃) ha ha1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have half2 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [centre, win, waist_eventually gp (root_log_small (show 0 < 1 / (200 * C) by positivity)), half2, self_mem_nhdsWithin] with d centre win small d2 d0 F hF z hz A h j B gap data sign hsg
  obtain ⟨hv, -⟩ := win F hF z hz
  obtain ⟨sm, sl, -⟩ := small _ hv
  obtain ⟨hu, hu1⟩ := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)
  have cen := centre A _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩ h j B gap data sign hsg
  set τ := referenceWaist γ b d with hτ
  change Real.sqrt τ ≤ _ at sm
  change Real.sqrt τ * |Real.log τ| ≤ _ at sl
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  have ρ2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  rw [le_div_iff₀ (by positivity)] at sm sl
  let R := 5 / 2 * Real.sqrt τ
  have hR : R = 5 / 2 * Real.sqrt τ := rfl
  obtain ⟨g, ξ, H, g1, g2, g3, -, g4, g5, g6, -⟩ := cen
  change ∀ w ∈ unitRing true, ‖R • w‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) ((R • w).re, (R • w).im) = g w at g1
  change ∀ w ∈ unitRing true, 2 * Real.sqrt τ ≤ ‖R • w‖ → ‖R • w‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
    interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData j) sign ((R • w).re, (R • w).im) = g w at g2
  change ∀ w ∈ unitRing true, 4 * Real.sqrt τ ≤ ‖R • w‖ → ∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧ halfTube _ _ (x, _) = (R • w, g w) at g3
  change ∀ x ∈ midRing true, x + ξ x ∈ unitRing true ∧ ‖ξ x‖ ≤ C * Real.sqrt τ ∧ halfTube _ _ (R • x, H x) = (R • (x + ξ x), g (x + ξ x)) ∧
    ∀ y ∈ side true, ‖y - x‖ ≤ 1 / 10 → ∀ s : ℝ, |s| ≤ 7 * Real.sqrt τ → halfTube _ _ (R • x, s) = (R • y, g y) → y = x + ξ x ∧ s = H x at g4
  change ∀ j ≤ 3, ∀ x ∈ midRing true, ‖iteratedFDerivWithin ℝ j H (midRing true) x‖ ≤ C * (τ * |Real.log τ|) at g6
  have R0 : 0 < R := by positivity
  have scale (x : ℂ) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ R0.ne', one_smul]
  have unscale (x : ℂ) : R⁻¹ • (R • x) = x := by rw [smul_smul, inv_mul_cancel₀ R0.ne', one_smul]
  have nR (x : ℂ) : ‖R⁻¹ • x‖ = ‖x‖ / R := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have down {x : ℂ} (hx : 0 ≤ x.re) : R⁻¹ • x ∈ side true := by
    change 0 ≤ (R⁻¹ • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hx
  have up {x : ℂ} (hx : x ∈ side true) : 0 ≤ (R • x).re := by
    rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg R0.le hx
  have unit {x : ℂ} (x0 : 0 ≤ x.re) (x1 : 5 / 4 * Real.sqrt τ < ‖x‖) (x2 : ‖x‖ < 5 * Real.sqrt τ) : R⁻¹ • x ∈ unitRing true :=
    ⟨down x0, by rw [nR, lt_div_iff₀ R0]; linarith, by rw [nR, div_lt_iff₀ R0]; linarith⟩
  have mid {x : ℂ} (x0 : 0 ≤ x.re) (x1 : 13 / 20 * R < ‖x‖) (x2 : ‖x‖ < 37 / 20 * R) : R⁻¹ • x ∈ midRing true :=
    ⟨down x0, by rw [nR, lt_div_iff₀ R0]; exact x1, by rw [nR, div_lt_iff₀ R0]; exact x2⟩
  let f : ℝ × ℝ → ℝ := fun q => g (R⁻¹ • (⟨q.1, q.2⟩ : ℂ))
  have ef (x : ℂ) : f (x.re, x.im) = g (R⁻¹ • x) := rfl
  refine ⟨f, fun y => R • (R⁻¹ • y + ξ (R⁻¹ • y)), fun y => H (R⁻¹ • y), ⟨fun x x0 x1 x2 => ?_, fun x x0 x1 x2 χ a k c' => ?_, fun x x0 x1 x2 => ?_⟩, fun y y0 y1 y2 => ?_, fun y y0 y1 y2 => ?_, fun y y0 y1 y2 x t h0 h1 h2 h3 => ?_, fun y y0 y1 y2 => ?_⟩
  · have := g1 (R⁻¹ • x) (unit x0 x1 (by linarith)) (by rw [scale]; exact x2)
    rwa [scale] at this
  · have := g2 (R⁻¹ • x) (unit x0 (by linarith) (by linarith)) (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a k c'
    rwa [scale] at this
  · obtain ⟨y, y0, y1, y2⟩ := g3 (R⁻¹ • x) (unit x0 (by linarith) x2) (by rw [scale]; exact x1)
    rw [scale] at y1 y2
    refine ⟨y, y0, y1, ?_⟩
    have l0 : 0 < halfLength (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle j)) y := zero_lt_one.trans_le (halfLength_one hu hu1 _ y0)
    refine (halfTube_space (θ := A.boundaryAngle j) (f := f) (w := x) (norm_pos_iff.mp (by linarith)) y2).trans ?_
    exact endpoint_length (normalPhase _ (markPoint _ _ y)).1 (normalPhase _ (markPoint _ _ y)).2 l0 _
  · obtain ⟨b1, b2, -, -⟩ := g4 _ (mid y0 y1 y2)
    have b0 := g6 0 (by norm_num) _ (mid y0 y1 y2)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at b0
    refine ⟨up b1.1, ?_, ?_⟩
    · rw [smul_add, scale, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg R0.le]
      have : R * ‖ξ (R⁻¹ • y)‖ ≤ R * (1 / 200) := mul_le_mul_of_nonneg_left (b2.trans (by linarith)) R0.le
      linarith
    · refine b0.trans ?_
      calc C * (τ * |Real.log τ|) = Real.sqrt τ * |Real.log τ| * C * Real.sqrt τ := by nth_rw 1 [← ρ2]; ring
        _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg s.le (abs_nonneg (Real.log τ))]) s.le
        _ = _ := one_mul _
  · obtain ⟨-, -, b3, -⟩ := g4 _ (mid y0 y1 y2)
    rw [scale] at b3
    rw [b3, ef, unscale]
  · obtain ⟨-, -, -, b4⟩ := g4 _ (mid y0 y1 y2)
    obtain ⟨e1, e2⟩ := b4 (R⁻¹ • x) (down h0) (by rw [← smul_sub, nR, div_le_iff₀ R0]; linarith) t h2 (by rw [scale, scale]; exact h3)
    exact ⟨by rw [← e1, scale], e2⟩
  · have m := mid y0 y1 y2
    have c : ContDiffWithinAt ℝ 3 H (side true) (R⁻¹ • y) := by
      have o : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      exact (contDiffWithinAt_inter (o.mem_nhds m.2)).mp (g5 _ m)
    exact ContDiffWithinAt.comp y (g := H) (f := fun y : ℂ => R⁻¹ • y) c (contDiffAt_id.const_smul _).contDiffWithinAt fun y hy => down hy

/-- **The height of the doubling over the catenoid at the boundary marks depends on the force through `referenceLift` only.** As `doubling_full_height_and_force`, for `y₀` in the closed half plane; `Xf` and `Sf` have
six derivatives on a full neighbourhood of `(referenceLift F₀, y₀)`, also if `y₀` lies on the straight edge. -/
theorem doubling_half_height_and_force (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ sign : ℝ, |sign| = 1 → ∀ y₀ : ℂ, 0 ≤ y₀.re → 7 / 10 * (5 / 2 * Real.sqrt τ) < ‖y₀‖ → ‖y₀‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → ∀ j : ZMod b,
      ∃ (Xf : LiftedData (ZMod γ) (ZMod b) × ℂ → ℂ) (Sf : LiftedData (ZMod γ) (ZMod b) × ℂ → ℝ), ContDiffAt ℝ 6 Xf (referenceLift γ b d F₀, y₀) ∧ ContDiffAt ℝ 6 Sf (referenceLift γ b d F₀, y₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, y₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (r : ℝ) (h : collarAtlas A τ d r) (α K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v → ∀ f : ℝ × ℝ → ℝ, IsHalfProfile h j B v sign f →
              ∀ (x : ℂ) (s : ℝ), 0 ≤ x.re → ‖x - y.2‖ ≤ 5 / 2 * Real.sqrt τ / 200 → |s| ≤ 7 * Real.sqrt τ → halfTube u (Real.Angle.toReal (A.boundaryAngle j)) (y.2, s) = (x, f (x.re, x.im)) →
                x = Xf (referenceLift γ b d y.1, y.2) ∧ s = Sf (referenceLift γ b d y.1, y.2) := by
  obtain ⟨r₃, _, K, _, _, -, -, -, -, -, glue⟩ := matched_doubling_pregluing γ b (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r, hr, tube⟩ := half_tube_radius
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := r / 10) (κ := 1) (by positivity) one_pos
  have half2 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [doubling_half_profile_and_force γ b, glue, doubling_half_height_exists γ b (α₀ := 1 / 2) (K₀ := K) (r₃ := r₃) (by norm_num) (by norm_num), win, half2, self_mem_nhdsWithin] with d prof glue height win d2 d0
  change 0 < d at d0
  intro τ u
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨cont, prof⟩ := prof
  have u1 : 1 / 2 ≤ u := realizationCriticalParameter_ge_half d2.le
  have u2 : u ≤ 3 / 4 := by
    have h : u ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  obtain ⟨t1, t2, t3, -⟩ := tube u u1 u2
  refine ⟨cont, fun F₀ hF₀ sign hsg y₀ re0 l0 l1 j => ?_⟩
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  let L := referenceLift γ b d
  let 𝒯 : LiftedData (ZMod γ) (ZMod b) × (ℂ × ℝ) → ℂ × ℝ := fun y => halfTube u 0 y.2
  have cT (P : LiftedData (ZMod γ) (ZMod b)) (v : ℂ × ℝ) (hv : ‖v‖ < r) : ContDiffAt ℝ ∞ 𝒯 (P, v) := ContDiffAt.comp (P, v) (g := halfTube u 0) (t1 v hv).1 contDiffAt_snd
  -- the solution at `F₀`
  obtain ⟨z₀, hz₀, -, -, h₀, _, _, B₀, gap₀, -, -, data₀, -⟩ := glue F₀ hF₀'
  obtain ⟨f₀, X₀, H₀, pf₀, near₀, point₀, uniq₀, smooth₀⟩ := height F₀ hF₀' z₀ hz₀ h₀ j (B₀ j) (gap₀ j) (data₀ j) sign hsg
  change ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → 0 ≤ (X₀ y).re ∧ ‖X₀ y - y‖ ≤ 5 / 2 * Real.sqrt τ / 200 ∧ |H₀ y| ≤ Real.sqrt τ at near₀
  change ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → _ at point₀
  change ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ∀ (x : ℂ) (s : ℝ), 0 ≤ x.re → ‖x - y‖ ≤ 5 / 2 * Real.sqrt τ / 10 → |s| ≤ 7 * Real.sqrt τ → _ at uniq₀
  change ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → _ at smooth₀
  obtain ⟨-, -, -, -, -, -, sm, -⟩ := win F₀ hF₀' z₀ hz₀
  change Real.sqrt τ ≤ r / 10 at sm
  have small2 (y : ℂ) (t : ℝ) (hy : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) (ht : |t| ≤ 7 * Real.sqrt τ) : ‖((y, t) : ℂ × ℝ)‖ < r :=
    (max_le (by change ‖y‖ ≤ 7 * Real.sqrt τ; linarith) ht).trans_lt (by linarith)
  -- the profile near a point of the half disc
  have local₀ (x : ℂ) (x0 : 0 ≤ x.re) (hx : ‖x - y₀‖ ≤ 5 / 2 * Real.sqrt τ / 150) := prof F₀ hF₀ sign hsg x x0 (by
      have := norm_sub_norm_le y₀ x
      rw [norm_sub_rev] at this; linarith) (by have := norm_sub_norm_le x y₀; linarith) j
  have at₀ {x : ℂ} (x0 : 0 ≤ x.re) {T : LiftedData (ZMod γ) (ZMod b) × ℂ → ℝ} (ev : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, x),
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 → let A := ForceBallField.referenceData γ b d z
        ∀ (r : ℝ) (h : collarAtlas A τ d r) (α K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v → ∀ f : ℝ × ℝ → ℝ, IsHalfProfile h j B v sign f → f (y.2.re, y.2.im) = T (L y.1, y.2)) :
      ∀ᶠ w in 𝓝[side true] x, f₀ (w.re, w.im) = T (L F₀, w) := by
    have c : Tendsto (fun w : ℂ => (F₀, w)) (𝓝[side true] x) (𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((Continuous.prodMk_right F₀).tendsto x).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun w hw => ⟨hF₀, hw⟩⟩
    exact (c.eventually ev).mono fun w h => h z₀ hz₀ _ h₀ _ _ _ _ (data₀ j) f₀ pf₀
  have a1 : 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y₀‖ := by linarith
  have a2 : ‖y₀‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) := by linarith
  obtain ⟨n0, n1, n2⟩ := near₀ y₀ re0 a1 a2
  obtain ⟨T, cTf, ev⟩ := local₀ (X₀ y₀) n0 (by linarith)
  have my : y₀ ∈ side true := re0
  have dH : DifferentiableWithinAt ℝ H₀ (side true) y₀ := (smooth₀ y₀ re0 a1 a2).differentiableWithinAt (by norm_num)
  have ring₀ : ∀ᶠ y : ℂ in 𝓝[side true] y₀, 0 ≤ y.re ∧ 7 / 10 * (5 / 2 * Real.sqrt τ) < ‖y‖ ∧ ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) :=
    eventually_mem_nhdsWithin.and (((continuous_norm.continuousAt.eventually (lt_mem_nhds l0)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds l1))).filter_mono nhdsWithin_le_nhds)
  have pt₀ : ∀ᶠ y : ℂ in 𝓝[side true] y₀, 𝒯 (L F₀, (y, H₀ y)) = (X₀ y, f₀ ((X₀ y).re, (X₀ y).im)) ∧ X₀ y ∈ side true := by
    filter_upwards [ring₀] with y hy
    have k1 : 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ := by linarith [hy.2.1]
    have k2 : ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) := by linarith [hy.2.2]
    obtain ⟨k3, -, k4⟩ := near₀ y hy.1 k1 k2
    exact ⟨(t2 _ _ (small2 y _ hy.2.2 (k4.trans (by linarith)))).2.symm.trans (point₀ y hy.1 k1 k2), k3⟩
  have nv := small2 y₀ _ l1 (n2.trans (by linarith))
  have cX : ContinuousWithinAt X₀ (side true) y₀ := by
    have h : ContinuousWithinAt (fun y => (𝒯 (L F₀, (y, H₀ y))).1) (side true) y₀ :=
      ((cT (L F₀) (y₀, H₀ y₀) nv).continuousAt.comp_continuousWithinAt (f := fun y => (L F₀, (y, H₀ y))) (continuousWithinAt_const.prodMk (continuousWithinAt_id.prodMk dH.continuousWithinAt))).fst
    exact h.congr_of_eventuallyEq (pt₀.mono fun y h => (congrArg Prod.fst h.1).symm) (congrArg Prod.fst (pt₀.self_of_nhdsWithin my).1).symm
  have cX' : Tendsto X₀ (𝓝[side true] y₀) (𝓝[side true] (X₀ y₀)) := tendsto_nhdsWithin_iff.mpr ⟨cX.tendsto, pt₀.mono fun y h => h.2⟩
  obtain ⟨Xf, Sf, cXf, cSf, sol⟩ := exists_height_function_within (𝒯 := 𝒯) (t := T) (p₀ := L F₀) (y₀ := y₀) (x₀ := X₀ y₀) (s₀ := H₀ y₀) (n := 6) (by norm_num) (side_unique true y₀ my) my
    ((cT _ _ nv).of_le (by simp)) (t3 (y₀, H₀ y₀) re0 nv) cTf dH rfl rfl (by
      filter_upwards [pt₀, cX'.eventually (at₀ n0 ev)] with y h1 h2
      rw [h1.1, h2])
  refine ⟨Xf, Sf, cXf, cSf, ?_⟩
  -- all solutions stay in a compact set, and at each of its points only one of them survives in the limit
  let Q : Set (ℂ × ℝ) := (closedBall y₀ (5 / 2 * Real.sqrt τ / 150) ∩ {x | 0 ≤ x.re}) ×ˢ Icc (-(7 * Real.sqrt τ)) (7 * Real.sqrt τ)
  have cQ : IsCompact Q := ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)).prod isCompact_Icc
  have key : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝 (F₀, y₀), ∀ w ∈ Q, y.1 ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) → 0 ≤ w.1.re →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 → let A := ForceBallField.referenceData γ b d z
        ∀ (r : ℝ) (h : collarAtlas A τ d r) (α K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v → ∀ f : ℝ × ℝ → ℝ, IsHalfProfile h j B v sign f →
          𝒯 (L y.1, (y.2, w.2)) = (w.1, f (w.1.re, w.1.im)) → w.1 = Xf (L y.1, y.2) ∧ w.2 = Sf (L y.1, y.2) := by
    refine cQ.eventually_forall_of_forall_eventually fun w hw => ?_
    let D : Set ((IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ)) := {v | v.1.1 ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) ∧ 0 ≤ v.2.1.re}
    have cL : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => L v.1.1) D ((F₀, y₀), w) :=
      ContinuousWithinAt.comp (g := L) (f := fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => v.1.1) (t := closedBall 0 (d ^ 2)) (cont F₀ hF₀) (by fun_prop) fun v hv => hv.1
    obtain ⟨T', cT', ev'⟩ := local₀ w.1 hw.1.2 (mem_closedBall_iff_norm.mp hw.1.1)
    have tq : Tendsto (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (v.1.1, v.2.1)) (𝓝[D] ((F₀, y₀), w)) (𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, w.1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (v.1.1, v.2.1)).tendsto ((F₀, y₀), w)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun v hv => ⟨hv.1, hv.2⟩⟩
    have prof' := tq.eventually ev'
    have nw := small2 y₀ w.2 l1 (abs_le.mpr hw.2)
    have c1 : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => 𝒯 (L v.1.1, (v.1.2, v.2.2))) D ((F₀, y₀), w) :=
      ContinuousAt.comp_continuousWithinAt (g := 𝒯) (f := fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (L v.1.1, (v.1.2, v.2.2))) (cT (L F₀) (y₀, w.2) nw).continuousAt (cL.prodMk (by fun_prop))
    have c2 : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (v.2.1, T' (L v.1.1, v.2.1))) D ((F₀, y₀), w) :=
      ContinuousWithinAt.prodMk (by fun_prop) (ContinuousAt.comp_continuousWithinAt (g := T') (f := fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (L v.1.1, v.2.1)) cT'.continuousAt (cL.prodMk (by fun_prop)))
    suffices h : ∀ᶠ v in 𝓝[D] ((F₀, y₀), w), 𝒯 (L v.1.1, (v.1.2, v.2.2)) = (v.2.1, T' (L v.1.1, v.2.1)) → v.2.1 = Xf (L v.1.1, v.1.2) ∧ v.2.2 = Sf (L v.1.1, v.1.2) by
      filter_upwards [eventually_nhdsWithin_iff.mp h, eventually_nhdsWithin_iff.mp prof'] with v h1 h2 hv hv0 z hz _ r hg α K B gap data f hf e
      exact h1 ⟨hv, hv0⟩ (by rw [e, h2 ⟨hv, hv0⟩ z hz r hg α K B gap data f hf])
    by_cases e : 𝒯 (L F₀, (y₀, w.2)) = (w.1, T' (L F₀, w.1))
    · have e' : halfTube u (Real.Angle.toReal ((ForceBallField.referenceData γ b d z₀).boundaryAngle j)) (y₀, w.2) = (w.1, f₀ (w.1.re, w.1.im)) := by
        rw [(at₀ hw.1.2 ev').self_of_nhdsWithin hw.1.2, ← e]
        exact (t2 _ _ nw).2
      obtain ⟨e1, e2⟩ := uniq₀ y₀ re0 a1 a2 w.1 w.2 hw.1.2 ((mem_closedBall_iff_norm.mp hw.1.1).trans (by linarith)) (abs_le.mpr hw.2) e'
      obtain rfl : w = (X₀ y₀, H₀ y₀) := Prod.ext e1 e2
      have c3 : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => ((L v.1.1, v.1.2), v.2)) D ((F₀, y₀), (X₀ y₀, H₀ y₀)) := (cL.prodMk (by fun_prop)).prodMk (by fun_prop)
      -- both local functions are the profile
      have prof2 := tq.eventually ev
      filter_upwards [c3.tendsto.eventually sol, prof', prof2, eventually_mem_nhdsWithin] with v h1 h2 h3 hv h
      refine h1 (h.trans ?_)
      obtain ⟨z, hz, -, -, hg, _, _, B, gap, -, -, data, -⟩ := glue v.1.1 (mem_closedBall_zero_iff.mp hv.1)
      obtain ⟨f, _, _, hf, -⟩ := height v.1.1 (mem_closedBall_zero_iff.mp hv.1) z hz hg j (B j) (gap j) (data j) sign hsg
      exact Prod.ext rfl ((h2 z hz _ hg _ _ _ _ (data j) f hf).symm.trans (h3 z hz _ hg _ _ _ _ (data j) f hf))
    · filter_upwards [(c1.prodMk c2).tendsto.eventually ((isClosed_diagonal (X := ℂ × ℝ)).isOpen_compl.mem_nhds e)] with v h1 h2
      exact absurd h2 h1
  have ring : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝 (F₀, y₀), ‖y.2 - y₀‖ ≤ 5 / 2 * Real.sqrt τ / 1000 ∧ ‖y.2‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) := by
    have h1 : ContinuousAt (fun y : IndependentDoublingForces γ b × ℂ => ‖y.2 - y₀‖) (F₀, y₀) := by fun_prop
    refine (h1.eventually (ge_mem_nhds (by simp only [sub_self, norm_zero]; positivity))).and ((continuousAt_snd (p := (F₀, y₀))).norm.eventually (gt_mem_nhds l1))
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, ring.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y h1 h2 hy z hz _ r hg α K B gap data f hf x t x0 hx ht' e
  refine h1 (x, t) ⟨⟨mem_closedBall_iff_norm.mpr ?_, x0⟩, abs_le.mp ht'⟩ hy.1 x0 z hz r hg α K B gap data f hf ?_
  · have := norm_sub_le_norm_sub_add_norm_sub x y.2 y₀
    linarith [h2.1]
  · rw [← e]
    exact (t2 _ _ (small2 y.2 t h2.2 ht')).2.symm


end Steklov.Realization.Analytic
