module

public import SteklovLean.Realization.Analytic.NeckActualOperator
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC1

@[expose] public section

/-! **Operators into the half-cut trace space `T_H^{1,α}`.** A linear family of functions on the open half cut with uniform `C^{1,α}` bounds, whose derivative vanishes at the
endpoints, is given by one bounded operator into the space of `C^{1,α}` functions on the closed half cut with zero derivative at the endpoints. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic.Jets
open Holder Neck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

theorem half_pi_le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]

/-- The one-sided derivative at an endpoint is determined on the open interval. -/
theorem endpoint_unique {g K : ℝ → ℝ} {L e d d' : ℝ} (hL : 0 < L) (he : e ∈ Icc (-L) L) (hg : HasDerivWithinAt g d (Icc (-L) L) e) (hK : HasDerivAt K d' e)
    (h : ∀ᶠ s in 𝓝[Ioo (-L) L] e, g s = K s) : d = d' := by
  have cl : e ∈ closure (Ioo (-L) L) := by rw [closure_Ioo (by linarith)]; exact he
  haveI : (𝓝[Ioo (-L) L] e).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  have g1 := hg.mono Ioo_subset_Icc_self
  have e0 : g e = K e := by
    have t1 : Tendsto g (𝓝[Ioo (-L) L] e) (𝓝 (g e)) := g1.continuousWithinAt
    have t2 : Tendsto K (𝓝[Ioo (-L) L] e) (𝓝 (K e)) := hK.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (t1.congr' h) t2
  have k1 := hK.hasDerivWithinAt (s := Ioo (-L) L) |>.congr_of_eventuallyEq h e0
  exact (uniqueDiffWithinAt_convex (convex_Ioo _ _) (by rw [interior_Ioo]; exact ⟨0, by constructor <;> linarith⟩) cl).eq_deriv _ g1 k1

/-- Compatibility on the open interval gives compatibility on the closed one. -/
theorem interval_compat {α : ℝ≥0} (f : BoundedContinuousFunction NeckHalfAngle ℝ) (g : Source NeckHalfAngle α) {F : ℝ → ℝ} (hF : ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → f x = F x.1)
    (hd : ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → HasDerivAt F (values g x) x.1) : (f, g) ∈ intervalC1Submodule half_pi_le α := by
  have hp := Real.pi_pos
  let H := intervalExtension half_pi_le (values g)
  have cH : Continuous H := continuous_intervalExtension _ _
  let Φ : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, H x
  have dΦ (s : ℝ) : HasDerivAt Φ (H s) s := intervalIntegral.integral_hasDerivAt_right (cH.intervalIntegrable _ _) cH.aestronglyMeasurable.stronglyMeasurableAtFilter cH.continuousAt
  let g0 := intervalExtension half_pi_le f
  have cg : Continuous g0 := continuous_intervalExtension _ _
  have io {s : ℝ} (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : g0 =ᶠ[𝓝 s] F := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    have := intervalExtension_on_interval half_pi_le f ⟨y, Ioo_subset_Icc_self hy⟩
    exact this.trans (hF ⟨y, Ioo_subset_Icc_self hy⟩ (abs_lt.mpr hy))
  have d0 (s : ℝ) (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : HasDerivAt (fun y => g0 y - Φ y) 0 s := by
    have h1 := (hd ⟨s, Ioo_subset_Icc_self hs⟩ (abs_lt.mpr hs)).congr_of_eventuallyEq (io hs)
    have h2 : H s = values g ⟨s, Ioo_subset_Icc_self hs⟩ := intervalExtension_on_interval half_pi_le (values g) ⟨s, Ioo_subset_Icc_self hs⟩
    have h3 := h1.sub (dΦ s)
    rw [h2, sub_self] at h3
    exact h3
  have z : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by constructor <;> linarith
  have c1 (s : ℝ) (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : g0 s - Φ s = g0 0 - Φ 0 :=
    (convex_Ioo _ _).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun y hy => (d0 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [fderivWithin_of_isOpen isOpen_Ioo hy]; ext; simp [(d0 y hy).deriv]) hs z
  have cΦ : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (dΦ s).continuousAt
  have c2 (s : ℝ) (hs : s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) : g0 s - Φ s = g0 0 - Φ 0 := by
    have cl : IsClosed {s | g0 s - Φ s = g0 0 - Φ 0} := isClosed_eq (cg.sub cΦ) continuous_const
    have h := closure_minimal (fun s hs => c1 s hs) cl
    rw [closure_Ioo (by linarith)] at h
    exact h hs
  intro x y
  have ex (x : NeckHalfAngle) : g0 x.1 = f x := intervalExtension_on_interval half_pi_le f x
  have e1 := c2 x.1 x.2
  have e2 := c2 y.1 y.2
  rw [ex] at e1 e2
  change f y - f x = ∫ s in x.1..y.1, H s
  rw [← intervalIntegral.integral_interval_sub_left (cH.intervalIntegrable 0 _) (cH.intervalIntegrable 0 _)]
  change f y - f x = Φ y.1 - Φ x.1
  linarith

/-- **Operators into `T_H^{1,α}`.** -/
theorem half_C1_operator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (F : V → ℝ → ℝ)
    (ad : ∀ u v x, F (u + v) x = F u x + F v x) (sm : ∀ (c : ℝ) u x, F (c • u) x = c * F u x) {M : ℝ} (hM : 0 ≤ M)
    (bd : ∀ u, ∀ x₀ : ℝ, |x₀| < Real.pi / 2 → HB1 {s | s ∈ ball x₀ 1 ∧ |s| < Real.pi / 2} α (M * ‖u‖) (F u))
    (edge : ∀ u, ∀ right : Bool, ∃ K : ℝ → ℝ, HasDerivAt K 0 (halfAngleEndpoint right).1 ∧
      ∀ᶠ s in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] (halfAngleEndpoint right).1, F u s = K s) :
    ∃ T : V →L[ℝ] HalfNeumannC1Jet α, (∀ u, ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → (T u).val.val.1 x = F u x.1) ∧ ‖T‖ ≤ 4 * M := by
  have hp := Real.pi_pos
  have loc (u) (x₀ : ℝ) (h : |x₀| < Real.pi / 2) : ∀ x ∈ {s | s ∈ ball x₀ 1 ∧ |s| < Real.pi / 2}, DifferentiableAt ℝ (F u) x ∧
      HB {s | s ∈ ball x₀ 1 ∧ |s| < Real.pi / 2} (hd α) (M * ‖u‖) (deriv (F u)) := fun x hx => by
    obtain ⟨-, f', h2, h3⟩ := bd u x₀ h
    have op : IsOpen {s | s ∈ ball x₀ 1 ∧ |s| < Real.pi / 2} := isOpen_ball.inter (isOpen_lt continuous_abs continuous_const)
    have d (y) (hy : y ∈ {s | s ∈ ball x₀ 1 ∧ |s| < Real.pi / 2}) : HasDerivAt (F u) (f' y) y := (h2 y hy).hasDerivAt (op.mem_nhds hy)
    exact ⟨(d x hx).differentiableAt, h3.congr fun y hy => (d y hy).deriv⟩
  have me (x : ℝ) (hx : |x| < Real.pi / 2) : x ∈ {s | s ∈ ball x 1 ∧ |s| < Real.pi / 2} := ⟨mem_ball_self one_pos, hx⟩
  have df (u) (x : ℝ) (hx : |x| < Real.pi / 2) : DifferentiableAt ℝ (F u) x := (loc u x hx x (me x hx)).1
  have dE : Dense {x : NeckHalfAngle | |x.1| < Real.pi / 2} := dense_interior (by positivity)
  obtain ⟨T0, a1, a2⟩ := exists_source_operator dE hα hα1 (fun u x => F u x.1) (fun u v x _ => ad u v x.1) (fun c u x _ => sm c u x.1) hM
    (fun u x hx => (bd u x.1 hx).1.bound x.1 (me _ hx)) (fun u x hx y hy hxy => (bd u x.1 hx).1.incr x.1 (me _ hx) y.1 ⟨by rw [mem_ball, dist_comm]; exact hxy.trans (by norm_num), hy⟩)
  obtain ⟨T1, b1, b2⟩ := exists_source_operator dE hα hα1 (fun u x => deriv (F u) x.1)
    (fun u v x hx => by
      have : F (u + v) = fun y => F u y + F v y := funext (ad u v)
      beta_reduce
      rw [this]
      exact deriv_fun_add (df u x hx) (df v x hx))
    (fun c u x hx => by
      have : F (c • u) = fun y => c * F u y := funext (sm c u)
      beta_reduce
      rw [this]
      exact deriv_const_mul c (df u x hx)) hM
    (fun u x hx => (loc u x.1 hx x.1 (me _ hx)).2.bound x.1 (me _ hx))
    (fun u x hx y hy hxy => (loc u x.1 hx x.1 (me _ hx)).2.incr x.1 (me _ hx) y.1 ⟨by rw [mem_ball, dist_comm]; exact hxy.trans (by norm_num), hy⟩)
  let L0 : V →L[ℝ] IntervalC1Ambient (-(Real.pi / 2)) (Real.pi / 2) α :=
    ((ContinuousLinearMap.fst ℝ _ _).comp ((sourceSubmodule NeckHalfAngle α).subtypeL.comp T0)).prod T1
  have m0 (u : V) : L0 u ∈ intervalC1Submodule half_pi_le α :=
    interval_compat (values (T0 u)) (T1 u) (F := F u) (fun x hx => a1 u x hx) fun x hx => by rw [b1 u x hx]; exact (df u x.1 hx).hasDerivAt
  let L1 : V →L[ℝ] HalfIntervalC1Jet α := L0.codRestrict _ m0
  have m1 (u : V) : L1 u ∈ halfNeumannC1Submodule α := by
    refine (mem_halfNeumannC1Submodule_iff α _).mpr fun right => ?_
    obtain ⟨K, k1, k2⟩ := edge u right
    refine endpoint_unique (by positivity) (halfAngleEndpoint right).2 (intervalC1Jet_hasDerivWithinAt (L1 u) (halfAngleEndpoint right)) k1 ?_
    filter_upwards [k2, self_mem_nhdsWithin] with s h1 h2
    rw [← h1]
    exact (intervalExtension_on_interval half_pi_le (values (T0 u)) ⟨s, Ioo_subset_Icc_self h2⟩).trans (a1 u ⟨s, Ioo_subset_Icc_self h2⟩ (abs_lt.mpr h2))
  refine ⟨L1.codRestrict _ m1, fun u x hx => a1 u x hx, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_⟩
  refine max_le ?_ ((T1.le_opNorm u).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg u)))
  exact (norm_fst_le (T0 u).val).trans ((T0.le_opNorm u).trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg u)))

end Steklov.Realization.Analytic.Jets
