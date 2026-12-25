module

public import SteklovLean.Realization.Analytic.OuterProfile

@[expose] public section

/-! **lem:continuity: the height of the doubling over the catenoid and the force.** In the ring of a full centre the surface is a normal graph over the catenoid. The point of the tangent plane over which it lies and its
height are locally one smooth function of the finite data and the point of the catenoid. -/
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

theorem equiv_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : E →L[ℝ] E} (h : Injective D) : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = D :=
  ⟨(LinearEquiv.ofInjectiveEndo (D : E →ₗ[ℝ] E) h).toContinuousLinearEquiv, by ext v; rfl⟩

/-- **A normal graph through a graph, with parameters.** `𝒯 (p, (y, s))` is a tube map with parameters, `t (p, ·)` a function on the plane. At `p₀` the graph of `t` is the normal graph of a differentiable
function `H` near `y₀`. Then for all parameters near `p₀` the solution `(x, s)` of `𝒯 (p, (y, s)) = (x, t (p, x))` near the given one is a function of `(p, y)`
as smooth as the data. The graph is needed only on a set `S` with unique derivatives at `y₀`, for instance a closed half plane with `y₀` on its edge. -/
theorem exists_height_function_within {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {𝒯 : P × (ℂ × ℝ) → ℂ × ℝ} {t : P × ℂ → ℝ} {p₀ : P} {y₀ x₀ : ℂ} {s₀ : ℝ} {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {S : Set ℂ} (hS : UniqueDiffWithinAt ℝ S y₀) (hy₀ : y₀ ∈ S)
    (cT : ContDiffAt ℝ n 𝒯 (p₀, (y₀, s₀))) (hA : ‖fderiv ℝ (fun v => 𝒯 (p₀, v)) (y₀, s₀) - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ 1 / 2) (ct : ContDiffAt ℝ n t (p₀, x₀))
    {X : ℂ → ℂ} {H : ℂ → ℝ} (hH : DifferentiableWithinAt ℝ H S y₀) (H0 : H y₀ = s₀) (X0 : X y₀ = x₀) (curve : ∀ᶠ y in 𝓝[S] y₀, 𝒯 (p₀, (y, H y)) = (X y, t (p₀, X y))) :
    ∃ (Xf : P × ℂ → ℂ) (Sf : P × ℂ → ℝ), ContDiffAt ℝ n Xf (p₀, y₀) ∧ ContDiffAt ℝ n Sf (p₀, y₀) ∧
      ∀ᶠ z : (P × ℂ) × (ℂ × ℝ) in 𝓝 ((p₀, y₀), (x₀, s₀)), 𝒯 (z.1.1, (z.1.2, z.2.2)) = (z.2.1, t (z.1.1, z.2.1)) → z.2.1 = Xf z.1 ∧ z.2.2 = Sf z.1 := by
  subst H0 X0
  have n0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have dT : HasFDerivAt (fun v => 𝒯 (p₀, v)) (fderiv ℝ (fun v => 𝒯 (p₀, v)) (y₀, H y₀)) (y₀, H y₀) :=
    ((cT.comp (y₀, H y₀) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt n0).hasFDerivAt
  obtain ⟨e, he⟩ := equiv_of_injective (D := fderiv ℝ (fun v => 𝒯 (p₀, v)) (y₀, H y₀)) ((injective_iff_map_eq_zero _).mpr fun v hv => by
    have h := ContinuousLinearMap.le_of_opNorm_le _ hA v
    rw [ContinuousLinearMap.sub_apply, hv, zero_sub, norm_neg] at h
    change ‖v‖ ≤ _ at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v]))
  rw [← he] at dT
  obtain ⟨g, cg, eg, near⟩ := exists_local_solution hn cT dT
  have base := curve.self_of_nhdsWithin hy₀
  rw [base] at cg eg
  -- the point of the base under the point of the graph
  let G : P × ℂ → ℂ × ℝ := fun z => g (z.1, (z.2, t z))
  have cG : ContDiffAt ℝ n G (p₀, X y₀) := ContDiffAt.comp (p₀, X y₀) (g := g) (f := fun z : P × ℂ => (z.1, (z.2, t z))) cg (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk ct))
  have G0 : G (p₀, X y₀) = (y₀, H y₀) := eg
  have dcurve : HasFDerivWithinAt (fun y => (y, H y)) ((ContinuousLinearMap.id ℝ ℂ).prod (fderivWithin ℝ H S y₀)) S y₀ := (hasFDerivWithinAt_id y₀ S).prodMk hH.hasFDerivWithinAt
  have dX : DifferentiableWithinAt ℝ X S y₀ := by
    have h : DifferentiableWithinAt ℝ (fun y => (𝒯 (p₀, (y, H y))).1) S y₀ := (dT.comp_hasFDerivWithinAt y₀ dcurve).differentiableWithinAt.fst
    exact h.congr_of_eventuallyEq (curve.mono fun y h => (congrArg Prod.fst h).symm) (congrArg Prod.fst base).symm
  have left : ∀ᶠ y in 𝓝[S] y₀, (G (p₀, X y)).1 = y := by
    have c : ContinuousWithinAt (fun y => (p₀, (y, H y))) S y₀ := continuousWithinAt_const.prodMk (continuousWithinAt_id.prodMk hH.continuousWithinAt)
    filter_upwards [curve, c.tendsto.eventually near] with y h1 h2
    change (g (p₀, (X y, t (p₀, X y)))).1 = y
    rw [← h1, h2]
  have dY : HasFDerivAt (fun x => (G (p₀, x)).1) (fderiv ℝ (fun x => (G (p₀, x)).1) (X y₀)) (X y₀) :=
    ((cG.comp (X y₀) (contDiffAt_const.prodMk contDiffAt_id)).fst.differentiableAt n0).hasFDerivAt
  have comp : (fderiv ℝ (fun x => (G (p₀, x)).1) (X y₀)).comp (fderivWithin ℝ X S y₀) = ContinuousLinearMap.id ℝ ℂ :=
    hS.eq (dY.comp_hasFDerivWithinAt y₀ dX.hasFDerivWithinAt) ((hasFDerivWithinAt_id y₀ S).congr_of_eventuallyEq left (left.self_of_nhdsWithin hy₀))
  have surj : Surjective (fderiv ℝ (fun x => (G (p₀, x)).1) (X y₀)) := fun v => ⟨fderivWithin ℝ X S y₀ v, congrArg (fun L : ℂ →L[ℝ] ℂ => L v) comp⟩
  obtain ⟨e', he'⟩ := equiv_of_injective (D := fderiv ℝ (fun x => (G (p₀, x)).1) (X y₀)) (LinearMap.injective_iff_surjective.mpr surj)
  rw [← he'] at dY
  obtain ⟨W, cW, eW, near'⟩ := exists_local_solution (H := fun z => (G z).1) hn cG.fst dY
  have e0 : (G (p₀, X y₀)).1 = y₀ := congrArg Prod.fst G0
  simp only [e0] at cW eW
  refine ⟨W, fun z => (G (z.1, W z)).2, cW, ?_, ?_⟩
  · have cG' : ContDiffAt ℝ n G ((p₀, y₀).1, W (p₀, y₀)) := by rw [eW]; exact cG
    exact (ContDiffAt.comp (p₀, y₀) (g := G) (f := fun z : P × ℂ => (z.1, W z)) cG' (contDiffAt_fst.prodMk cW)).snd
  · have c1 : ContinuousAt (fun z : (P × ℂ) × (ℂ × ℝ) => (z.1.1, (z.1.2, z.2.2))) ((p₀, y₀), (X y₀, H y₀)) := by fun_prop
    have c2 : ContinuousAt (fun z : (P × ℂ) × (ℂ × ℝ) => (z.1.1, z.2.1)) ((p₀, y₀), (X y₀, H y₀)) := by fun_prop
    filter_upwards [c1.eventually near, c2.eventually near'] with z h1 h2 h
    rw [h] at h1
    have h1 : G (z.1.1, z.2.1) = (z.1.2, z.2.2) := h1
    rw [h1] at h2
    have h2 : W z.1 = z.2.1 := h2
    refine ⟨h2.symm, ?_⟩
    change _ = (G (z.1.1, W z.1)).2
    rw [h2, h1]

/-- **A normal graph through a graph, with parameters.** `𝒯 (p, (y, s))` is a tube map with parameters, `t (p, ·)` a function on the plane. At `p₀` the graph of `t` is the normal graph of a differentiable
function `H` near `y₀`. Then for all parameters near `p₀` the solution `(x, s)` of `𝒯 (p, (y, s)) = (x, t (p, x))` near the given one is a smooth function of `(p, y)`. -/
theorem exists_height_function {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {𝒯 : P × (ℂ × ℝ) → ℂ × ℝ} {t : P × ℂ → ℝ} {p₀ : P} {y₀ x₀ : ℂ} {s₀ : ℝ}
    (cT : ContDiffAt ℝ ∞ 𝒯 (p₀, (y₀, s₀))) (hA : ‖fderiv ℝ (fun v => 𝒯 (p₀, v)) (y₀, s₀) - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ 1 / 2) (ct : ContDiffAt ℝ ∞ t (p₀, x₀))
    {X : ℂ → ℂ} {H : ℂ → ℝ} (hH : DifferentiableAt ℝ H y₀) (H0 : H y₀ = s₀) (X0 : X y₀ = x₀) (curve : ∀ᶠ y in 𝓝 y₀, 𝒯 (p₀, (y, H y)) = (X y, t (p₀, X y))) :
    ∃ (Xf : P × ℂ → ℂ) (Sf : P × ℂ → ℝ), ContDiffAt ℝ ∞ Xf (p₀, y₀) ∧ ContDiffAt ℝ ∞ Sf (p₀, y₀) ∧
      ∀ᶠ z : (P × ℂ) × (ℂ × ℝ) in 𝓝 ((p₀, y₀), (x₀, s₀)), 𝒯 (z.1.1, (z.1.2, z.2.2)) = (z.2.1, t (z.1.1, z.2.1)) → z.2.1 = Xf z.1 ∧ z.2.2 = Sf z.1 := by
  obtain ⟨Xf, Sf, h⟩ := exists_height_function_within (n := ∞) (by simp) uniqueDiffWithinAt_univ (mem_univ y₀) cT hA ct hH.differentiableWithinAt H0 X0 (by rwa [nhdsWithin_univ])
  exact ⟨Xf, Sf, h⟩

/-- The normal tube of the catenoid at the height `t`, as a function of `t` and the point. It does not depend on the angle. -/
def tubeLift (c : ℝ) (z : ℝ × (ℂ × ℝ)) : ℂ × ℝ := annulusRadius c z.1 • fullModel (Real.tanh z.1, (Real.cosh z.1)⁻¹) ((annulusRadius c z.1)⁻¹ • z.2)

theorem tubeLift_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : ContDiff ℝ ∞ (tubeLift c) := by
  have l : ContDiff ℝ ∞ (annulusRadius c) := contDiff_const.mul Real.contDiff_cosh
  have l0 (t : ℝ) : annulusRadius c t ≠ 0 := (annulusRadius_pos hc hc1 t).ne'
  have ch (t : ℝ) : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have th : ContDiff ℝ ∞ Real.tanh := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh ch
  have a : ContDiff ℝ ∞ (fun z : ℝ × (ℂ × ℝ) => ((Real.tanh z.1, (Real.cosh z.1)⁻¹), (annulusRadius c z.1)⁻¹ • z.2)) :=
    ((th.comp contDiff_fst).prodMk ((Real.contDiff_cosh.comp contDiff_fst).inv fun z => ch z.1)).prodMk (((l.comp contDiff_fst).inv fun z => l0 z.1).smul contDiff_snd)
  refine contDiff_iff_contDiffAt.mpr fun z => (l.comp contDiff_fst).contDiffAt.smul ?_
  refine ContDiffAt.comp z (g := fun z : (ℝ × ℝ) × (ℂ × ℝ) => fullModel z.1 z.2) (f := fun z : ℝ × (ℂ × ℝ) => ((Real.tanh z.1, (Real.cosh z.1)⁻¹), (annulusRadius c z.1)⁻¹ • z.2)) ?_ a.contDiffAt
  refine fullModel_joint fun h => ?_
  have := (shiftCosh_eq z.1 ((annulusRadius c z.1)⁻¹ • z.2).1.re).1
  rw [show shiftCosh (Real.tanh z.1) ((annulusRadius c z.1)⁻¹ • z.2).1.re = 0 from h, mul_zero] at this
  exact ch _ this

theorem tubeLift_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {t : ℝ} (θ : ℝ) (h12 : 12 ≤ annulusRadius c t) {v : ℂ × ℝ} (hv : ‖v‖ ≤ 1 / 2) : fullTube hc hc1 t θ v = tubeLift c (t, v) :=
  fullTube_model hc hc1 t θ (far_radius t h12 ((Complex.abs_re_le_norm _).trans ((norm_fst_le v).trans hv))) ((norm_snd_le v).trans hv)

/-- Near the centre the differential of the tube is close to the identity. -/
theorem tubeLift_deriv : ∃ r : ℝ, 0 < r ∧ ∀ (c : ℝ) (_ : 0 < c) (_ : c < 1) (t : ℝ), 12 ≤ annulusRadius c t → ∀ v : ℂ × ℝ, ‖v‖ < r →
    ‖fderiv ℝ (fun v => tubeLift c (t, v)) v - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ 1 / 2 := by
  obtain ⟨r, M, hr, hM, b⟩ := tube_bounds_full
  refine ⟨min (min r (1 / 2)) (1 / (2 * (M 2 + 1))), by have := hM 2; positivity, fun c hc hc1 t h12 v hv => ?_⟩
  obtain ⟨hv, v3⟩ := lt_min_iff.mp hv
  obtain ⟨v1, v2⟩ := lt_min_iff.mp hv
  have m : v ∈ tube false r := by rw [tube_false]; exact mem_ball_zero_iff.mpr v1
  have h := tube_deriv (b c hc hc1 t 0 h12) hr m
  rw [tube_false, fderivWithin_of_isOpen isOpen_ball (mem_ball_zero_iff.mpr v1)] at h
  have ev : fullTube hc hc1 t 0 =ᶠ[𝓝 v] fun v => tubeLift c (t, v) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr v2)] with w hw
    exact tubeLift_eq hc hc1 0 h12 (mem_ball_zero_iff.mp hw).le
  rw [ev.fderiv_eq] at h
  refine h.trans ?_
  have m2 := hM 2
  calc M 2 * ‖v‖ ≤ M 2 * (1 / (2 * (M 2 + 1))) := mul_le_mul_of_nonneg_left v3.le m2
    _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith

/-- `X` and `H` describe the surface with the profile `f` as a normal graph over the catenoid in the ring `13/20 R < |y| < 37/20 R`, `R = 5/2 √τ`: the point at the distance `H y` on the normal at `y` is
the point of the graph of `f` over `X y`. There is no other such point nearby. -/
structure IsFullHeight {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)) (τ : ℝ) (f : ℝ × ℝ → ℝ) (X : ℂ → ℂ) (H : ℂ → ℝ) : Prop where
  near : ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ‖X y - y‖ ≤ 5 / 2 * Real.sqrt τ / 200 ∧ |H y| ≤ Real.sqrt τ
  point : ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, H y) = (X y, f ((X y).re, (X y).im))
  unique : ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ∀ (x : ℂ) (s : ℝ), ‖x - y‖ ≤ 5 / 2 * Real.sqrt τ / 10 → |s| ≤ 7 * Real.sqrt τ →
    fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, s) = (x, f (x.re, x.im)) → x = X y ∧ s = H y
  smooth : ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ContDiffAt ℝ 3 H y

/-- For small `d`, every force of the ball, every full centre and both sides the surface has a profile and a height. -/
theorem doubling_full_height_exists (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ : ℝ} (ha : 0 < α₀) (ha1 : α₀ < 1) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1), ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → let A := ForceBallField.referenceData γ b d z
        ∀ (h : fullGraphs A (referenceWaist γ b d) d) (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A (referenceWaist γ b d) d α₀ K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
          ∃ (f : ℝ × ℝ → ℝ) (X : ℂ → ℂ) (H : ℂ → ℝ), IsFullProfile hu hu1 h i B gap sign f ∧ IsFullHeight hu hu1 (A.fullPole i).val (referenceWaist γ b d) f X H := by
  obtain ⟨C, hC, centre⟩ := full_centre_height γ b (K₀ := K₀) ha ha1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [centre, win, waist_eventually gp (root_log_small (show 0 < 1 / (200 * C) by positivity))] with d centre win small hu hu1 F hF z hz A h i B gap data sign hsg
  obtain ⟨hv, -⟩ := win F hF z hz
  obtain ⟨sm, sl, -⟩ := small _ hv
  set τ := referenceWaist γ b d with hτ
  change Real.sqrt τ ≤ _ at sm
  change Real.sqrt τ * |Real.log τ| ≤ _ at sl
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  have ρ2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  rw [le_div_iff₀ (by positivity)] at sm sl
  obtain ⟨g, ξ, H, g1, g2, g3, -, g4, g5, g6⟩ := centre F hF z hz hu hu1 h i B gap data sign hsg
  set R := 5 / 2 * Real.sqrt τ with hR
  have R0 : 0 < R := by positivity
  have scale (x : ℂ) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ R0.ne', one_smul]
  have unscale (x : ℂ) : R⁻¹ • (R • x) = x := by rw [smul_smul, inv_mul_cancel₀ R0.ne', one_smul]
  have nR (x : ℂ) : ‖R⁻¹ • x‖ = ‖x‖ / R := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have unit {x : ℂ} (x1 : 5 / 4 * Real.sqrt τ < ‖x‖) (x2 : ‖x‖ < 5 * Real.sqrt τ) : R⁻¹ • x ∈ unitRing false :=
    ⟨mem_univ _, by rw [nR, lt_div_iff₀ R0]; linarith, by rw [nR, div_lt_iff₀ R0]; linarith⟩
  have mid {x : ℂ} (x1 : 13 / 20 * R < ‖x‖) (x2 : ‖x‖ < 37 / 20 * R) : R⁻¹ • x ∈ midRing false :=
    ⟨mem_univ _, by rw [nR, lt_div_iff₀ R0]; exact x1, by rw [nR, div_lt_iff₀ R0]; exact x2⟩
  let f : ℝ × ℝ → ℝ := fun q => g (R⁻¹ • (⟨q.1, q.2⟩ : ℂ))
  have ef (x : ℂ) : f (x.re, x.im) = g (R⁻¹ • x) := rfl
  refine ⟨f, fun y => R • (R⁻¹ • y + ξ (R⁻¹ • y)), fun y => H (R⁻¹ • y), ⟨fun x x1 x2 => ?_, fun x x1 x2 χ a k b' c' => ?_, fun x x1 x2 => ?_⟩, fun y y1 y2 => ?_, fun y y1 y2 => ?_, fun y y1 y2 x t h1 h2 h3 => ?_, fun y y1 y2 => ?_⟩
  · have := g1 (R⁻¹ • x) (unit x1 (by linarith)) (by rw [scale]; exact x2)
    rwa [scale] at this
  · have := g2 (R⁻¹ • x) (unit (by linarith) (by linarith)) (by rw [scale]; exact x1) (by rw [scale]; exact x2) χ a k b' c'
    rwa [scale] at this
  · obtain ⟨y, y1, y2⟩ := g3 (R⁻¹ • x) (unit (by linarith) x2) (by rw [scale]; exact x1)
    rw [scale] at y1 y2
    exact ⟨y, y1, fullTube_space hu hu1 _ (f := f) y2⟩
  · obtain ⟨-, b2, -, -⟩ := g4 _ (mid y1 y2)
    have b0 := g6 0 (by norm_num) _ (mid y1 y2)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at b0
    constructor
    · rw [smul_add, scale, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg R0.le]
      have : R * ‖ξ (R⁻¹ • y)‖ ≤ R * (1 / 200) := mul_le_mul_of_nonneg_left (b2.trans (by linarith)) R0.le
      linarith
    · refine b0.trans ?_
      calc C * (τ * |Real.log τ|) = Real.sqrt τ * |Real.log τ| * C * Real.sqrt τ := by nth_rw 1 [← ρ2]; ring
        _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg s.le (abs_nonneg (Real.log τ))]) s.le
        _ = _ := one_mul _
  · obtain ⟨-, -, b3, -⟩ := g4 _ (mid y1 y2)
    rw [scale] at b3
    rw [b3, ef, unscale]
  · obtain ⟨-, -, -, b4⟩ := g4 _ (mid y1 y2)
    obtain ⟨e1, e2⟩ := b4 (R⁻¹ • x) (by rw [← smul_sub, nR, div_le_iff₀ R0]; linarith) t h2 (by rw [scale, scale]; exact h3)
    exact ⟨by rw [← e1, scale], e2⟩
  · have o : IsOpen (midRing false) := midRing_open
    have c : ContDiffAt ℝ 3 H (R⁻¹ • y) := g5.contDiffAt (o.mem_nhds (mid y1 y2))
    exact ContDiffAt.comp y (g := H) (f := fun y : ℂ => R⁻¹ • y) c (contDiffAt_id.const_smul _)

/-- **The height of the doubling over the catenoid depends on the force through `referenceLift` only.** For small `d`, every force `F₀` of the ball and every `y₀` with `7/10 R < |y₀| < 7/4 R`, `R = 5/2 √τ`, there are
functions `Xf`, `Sf`, smooth at `(referenceLift F₀, y₀)`, such that for the forces `F` of the ball near `F₀` and all `y` near `y₀` every point of the surface near `y` on the normal at `y` lies over
`Xf (referenceLift F, y)` at the distance `Sf (referenceLift F, y)`. -/
theorem doubling_full_height_and_force (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∃ (hu : 0 < u) (hu1 : u < 1), ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ sign : ℝ, |sign| = 1 → ∀ y₀ : ℂ, 7 / 10 * (5 / 2 * Real.sqrt τ) < ‖y₀‖ → ‖y₀‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → ∀ i : ZMod γ,
      ∃ (Xf : LiftedData (ZMod γ) (ZMod b) × ℂ → ℂ) (Sf : LiftedData (ZMod γ) (ZMod b) × ℂ → ℝ), ContDiffAt ℝ ∞ Xf (referenceLift γ b d F₀, y₀) ∧ ContDiffAt ℝ ∞ Sf (referenceLift γ b d F₀, y₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, y₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            let p := (A.fullPole i).val
            ∀ (h : fullGraphs A τ d) (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ f : ℝ × ℝ → ℝ, IsFullProfile hu hu1 h i B gap sign f →
              ∀ (x : ℂ) (s : ℝ), ‖x - y.2‖ ≤ 5 / 2 * Real.sqrt τ / 200 → |s| ≤ 7 * Real.sqrt τ → fullTube hu hu1 p.1 (Real.Angle.toReal p.2) (y.2, s) = (x, f (x.re, x.im)) →
                x = Xf (referenceLift γ b d y.1, y.2) ∧ s = Sf (referenceLift γ b d y.1, y.2) := by
  obtain ⟨_, K, _, _, _, -, -, -, -, -, glue⟩ := matched_doubling_pregluing γ b (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r, hr, small⟩ := tubeLift_deriv
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := min (1 / 20) (r / 10)) (κ := 1) (by positivity) one_pos
  filter_upwards [doubling_full_profile_and_force γ b, glue, doubling_full_height_exists γ b (α₀ := 1 / 2) (K₀ := K) (by norm_num) (by norm_num), win, matched_centres γ b, full_centres_far 1] with d prof glue height win cen far
  intro τ u
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨hu, hu1, cont, prof⟩ := prof
  refine ⟨hu, hu1, cont, fun F₀ hF₀ sign hsg y₀ l0 l1 i => ?_⟩
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  let L := referenceLift γ b d
  -- the tube of every force of the ball
  have tubes (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F) :
      Real.sqrt τ ≤ 1 / 20 ∧ Real.sqrt τ ≤ r / 10 ∧ 12 ≤ annulusRadius u ((L F).1 i).1 ∧ ∀ v : ℂ × ℝ, ‖v‖ ≤ 1 / 2 →
        fullTube hu hu1 ((ForceBallField.referenceData γ b d z).fullPole i).val.1 (Real.Angle.toReal ((ForceBallField.referenceData γ b d z).fullPole i).val.2) v = tubeLift u (((L F).1 i).1, v) := by
    obtain ⟨-, _, _, _, hp, _, sm, -⟩ := win F hF z hz
    obtain ⟨sm1, sm2⟩ := le_min_iff.mp sm
    have h12 : 12 ≤ annulusRadius u ((ForceBallField.referenceData γ b d z).fullPole i).val.1 := far _ (cen F hF z hz i)
    have e := (referenceLift_isLift γ b hz).height i
    refine ⟨sm1, sm2, by rw [← e]; exact h12, fun v hv => ?_⟩
    rw [tubeLift_eq hu hu1 _ h12 hv, e]
  let 𝒯 : LiftedData (ZMod γ) (ZMod b) × (ℂ × ℝ) → ℂ × ℝ := fun y => tubeLift u ((y.1.1 i).1, y.2)
  have cT : ContDiff ℝ ∞ 𝒯 := (tubeLift_smooth hu hu1).comp (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData (ZMod γ) (ZMod b) × (ℂ × ℝ) => ((y.1.1 i).1, y.2))
  -- the solution at `F₀`
  obtain ⟨z₀, hz₀, -, h₀, -, B₀, gap₀, -, -, -, data₀, -⟩ := glue F₀ hF₀'
  obtain ⟨f₀, X₀, H₀, pf₀, near₀, point₀, uniq₀, smooth₀⟩ := height hu hu1 F₀ hF₀' z₀ hz₀ h₀ i (B₀ i) (gap₀ i) (data₀ i) sign hsg
  change ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ‖X₀ y - y‖ ≤ 5 / 2 * Real.sqrt τ / 200 ∧ |H₀ y| ≤ Real.sqrt τ at near₀
  change ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → _ at point₀
  change ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ∀ (x : ℂ) (s : ℝ), ‖x - y‖ ≤ 5 / 2 * Real.sqrt τ / 10 → |s| ≤ 7 * Real.sqrt τ → _ at uniq₀
  change ∀ y : ℂ, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → _ at smooth₀
  obtain ⟨sm1, sm2, far₀, tube₀⟩ := tubes F₀ hF₀' z₀ hz₀
  have small2 (y : ℂ) (t : ℝ) (hy : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ)) (ht : |t| ≤ 7 * Real.sqrt τ) : ‖((y, t) : ℂ × ℝ)‖ ≤ 7 * Real.sqrt τ :=
    max_le (by change ‖y‖ ≤ _; linarith) ht
  -- the profile near a point of the disc
  have local₀ (x : ℂ) (hx : ‖x - y₀‖ ≤ 5 / 2 * Real.sqrt τ / 150) := prof F₀ hF₀ sign hsg x (by
      have := norm_sub_norm_le y₀ x
      rw [norm_sub_rev] at this; linarith) (by have := norm_sub_norm_le x y₀; linarith) i
  have at₀ {x : ℂ} {T : LiftedData (ZMod γ) (ZMod b) × ℂ → ℝ} (ev : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x),
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 → let A := ForceBallField.referenceData γ b d z
        ∀ (h : fullGraphs A τ d) (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ f : ℝ × ℝ → ℝ, IsFullProfile hu hu1 h i B gap sign f → f (y.2.re, y.2.im) = T (L y.1, y.2)) :
      ∀ᶠ w in 𝓝 x, f₀ (w.re, w.im) = T (L F₀, w) := by
    have c : Tendsto (fun w : ℂ => (F₀, w)) (𝓝 x) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(Continuous.prodMk_right F₀).tendsto x, Eventually.of_forall fun w => ⟨hF₀, mem_univ _⟩⟩
    exact (c.eventually ev).mono fun w h => h z₀ hz₀ h₀ _ _ _ _ (data₀ i) f₀ pf₀
  have a1 : 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y₀‖ := by linarith
  have a2 : ‖y₀‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) := by linarith
  obtain ⟨n1, n2⟩ := near₀ y₀ a1 a2
  obtain ⟨T, cTf, ev⟩ := local₀ (X₀ y₀) (by linarith)
  have dH : DifferentiableAt ℝ H₀ y₀ := (smooth₀ y₀ a1 a2).differentiableAt (by norm_num)
  have ring₀ : ∀ᶠ y : ℂ in 𝓝 y₀, 7 / 10 * (5 / 2 * Real.sqrt τ) < ‖y‖ ∧ ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds l0)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds l1))
  have pt₀ : ∀ᶠ y : ℂ in 𝓝 y₀, 𝒯 (L F₀, (y, H₀ y)) = (X₀ y, f₀ ((X₀ y).re, (X₀ y).im)) := by
    filter_upwards [ring₀] with y hy
    have k1 : 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ := by linarith [hy.1]
    have k2 : ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) := by linarith [hy.2]
    exact (tube₀ _ ((small2 y _ hy.2 ((near₀ y k1 k2).2.trans (by linarith))).trans (by linarith))).symm.trans (point₀ y k1 k2)
  have cX : ContinuousAt X₀ y₀ := by
    have h : ContinuousAt (fun y => (𝒯 (L F₀, (y, H₀ y))).1) y₀ :=
      (cT.continuous.continuousAt.comp (f := fun y => (L F₀, (y, H₀ y))) (continuousAt_const.prodMk (continuousAt_id.prodMk dH.continuousAt))).fst
    exact h.congr (pt₀.mono fun y h => congrArg Prod.fst h)
  obtain ⟨Xf, Sf, cXf, cSf, sol⟩ := exists_height_function (𝒯 := 𝒯) (t := T) (p₀ := L F₀) (y₀ := y₀) (x₀ := X₀ y₀) (s₀ := H₀ y₀) cT.contDiffAt
    (small u hu hu1 _ far₀ _ ((small2 y₀ _ l1 (n2.trans (by linarith))).trans_lt (by linarith))) cTf dH rfl rfl (by
      filter_upwards [pt₀, cX.eventually (at₀ ev)] with y h1 h2
      rw [h1, h2])
  refine ⟨Xf, Sf, cXf, cSf, ?_⟩
  -- all solutions stay in a compact set, and at each of its points only one of them survives in the limit
  let Q : Set (ℂ × ℝ) := closedBall y₀ (5 / 2 * Real.sqrt τ / 150) ×ˢ Icc (-(7 * Real.sqrt τ)) (7 * Real.sqrt τ)
  have cQ : IsCompact Q := (isCompact_closedBall _ _).prod isCompact_Icc
  have key : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝 (F₀, y₀), ∀ w ∈ Q, y.1 ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 → let A := ForceBallField.referenceData γ b d z
        ∀ (h : fullGraphs A τ d) (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ f : ℝ × ℝ → ℝ, IsFullProfile hu hu1 h i B gap sign f →
          𝒯 (L y.1, (y.2, w.2)) = (w.1, f (w.1.re, w.1.im)) → w.1 = Xf (L y.1, y.2) ∧ w.2 = Sf (L y.1, y.2) := by
    refine cQ.eventually_forall_of_forall_eventually fun w hw => ?_
    let D : Set ((IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ)) := {v | v.1.1 ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)}
    have cL : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => L v.1.1) D ((F₀, y₀), w) :=
      ContinuousWithinAt.comp (g := L) (f := fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => v.1.1) (t := closedBall 0 (d ^ 2)) (cont F₀ hF₀) (by fun_prop) fun v hv => hv
    obtain ⟨T', cT', ev'⟩ := local₀ w.1 (mem_closedBall_iff_norm.mp hw.1)
    have tq : Tendsto (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (v.1.1, v.2.1)) (𝓝[D] ((F₀, y₀), w)) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, w.1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (v.1.1, v.2.1)).tendsto ((F₀, y₀), w)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun v hv => ⟨hv, mem_univ _⟩⟩
    have prof' := tq.eventually ev'
    have c1 : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => 𝒯 (L v.1.1, (v.1.2, v.2.2))) D ((F₀, y₀), w) :=
      cT.continuous.continuousAt.comp_continuousWithinAt (f := fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (L v.1.1, (v.1.2, v.2.2))) (cL.prodMk (by fun_prop))
    have c2 : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (v.2.1, T' (L v.1.1, v.2.1))) D ((F₀, y₀), w) :=
      ContinuousWithinAt.prodMk (by fun_prop) (ContinuousAt.comp_continuousWithinAt (g := T') (f := fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => (L v.1.1, v.2.1)) cT'.continuousAt (cL.prodMk (by fun_prop)))
    suffices h : ∀ᶠ v in 𝓝[D] ((F₀, y₀), w), 𝒯 (L v.1.1, (v.1.2, v.2.2)) = (v.2.1, T' (L v.1.1, v.2.1)) → v.2.1 = Xf (L v.1.1, v.1.2) ∧ v.2.2 = Sf (L v.1.1, v.1.2) by
      filter_upwards [eventually_nhdsWithin_iff.mp h, eventually_nhdsWithin_iff.mp prof'] with v h1 h2 hv z hz _ hg α K B gap data f hf e
      exact h1 hv (by rw [e, h2 hv z hz hg α K B gap data f hf])
    by_cases e : 𝒯 (L F₀, (y₀, w.2)) = (w.1, T' (L F₀, w.1))
    · have e' : fullTube hu hu1 ((ForceBallField.referenceData γ b d z₀).fullPole i).val.1 (Real.Angle.toReal ((ForceBallField.referenceData γ b d z₀).fullPole i).val.2) (y₀, w.2) = (w.1, f₀ (w.1.re, w.1.im)) := by
        rw [(at₀ ev').self_of_nhds, ← e]
        exact tube₀ _ ((small2 y₀ _ l1 (abs_le.mpr hw.2)).trans (by linarith))
      obtain ⟨e1, e2⟩ := uniq₀ y₀ a1 a2 w.1 w.2 ((mem_closedBall_iff_norm.mp hw.1).trans (by linarith)) (abs_le.mpr hw.2) e'
      obtain rfl : w = (X₀ y₀, H₀ y₀) := Prod.ext e1 e2
      have c3 : ContinuousWithinAt (fun v : (IndependentDoublingForces γ b × ℂ) × (ℂ × ℝ) => ((L v.1.1, v.1.2), v.2)) D ((F₀, y₀), (X₀ y₀, H₀ y₀)) := (cL.prodMk (by fun_prop)).prodMk (by fun_prop)
      -- both local functions are the profile
      have prof2 := tq.eventually ev
      filter_upwards [c3.tendsto.eventually sol, prof', prof2, eventually_mem_nhdsWithin] with v h1 h2 h3 hv h
      refine h1 (h.trans ?_)
      obtain ⟨z, hz, -, hg, -, B, gap, -, -, -, data, -⟩ := glue v.1.1 (mem_closedBall_zero_iff.mp hv)
      obtain ⟨f, _, _, hf, -⟩ := height hu hu1 v.1.1 (mem_closedBall_zero_iff.mp hv) z hz hg i (B i) (gap i) (data i) sign hsg
      exact Prod.ext rfl ((h2 z hz hg _ _ _ _ (data i) f hf).symm.trans (h3 z hz hg _ _ _ _ (data i) f hf))
    · filter_upwards [(c1.prodMk c2).tendsto.eventually ((isClosed_diagonal (X := ℂ × ℝ)).isOpen_compl.mem_nhds e)] with v h1 h2
      exact absurd h2 h1
  have ring : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝 (F₀, y₀), ‖y.2 - y₀‖ ≤ 5 / 2 * Real.sqrt τ / 1000 ∧ ‖y.2‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) := by
    have h1 : ContinuousAt (fun y : IndependentDoublingForces γ b × ℂ => ‖y.2 - y₀‖) (F₀, y₀) := by fun_prop
    refine (h1.eventually (ge_mem_nhds (by simp only [sub_self, norm_zero]; positivity))).and ((continuousAt_snd (p := (F₀, y₀))).norm.eventually (gt_mem_nhds l1))
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, ring.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y h1 h2 hy z hz _ _ hg α K B gap data f hf x t hx ht' e
  refine h1 (x, t) ⟨mem_closedBall_iff_norm.mpr ?_, abs_le.mp ht'⟩ hy.1 z hz hg α K B gap data f hf ?_
  · have := norm_sub_le_norm_sub_add_norm_sub x y.2 y₀
    linarith [h2.1]
  · obtain ⟨-, -, -, tb⟩ := tubes y.1 (mem_closedBall_zero_iff.mp hy.1) z hz
    rw [← e]
    exact (tb _ ((small2 y.2 t h2.2 ht').trans (by linarith))).symm


end Steklov.Realization.Analytic
