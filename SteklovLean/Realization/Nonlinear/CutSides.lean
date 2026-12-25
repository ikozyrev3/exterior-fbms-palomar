module

public import SteklovLean.Realization.Nonlinear.CutChange

@[expose] public section

/-! **The coordinate change at an interior point of a half cut**: `∂_φ g = (0, 1)`, `s ∂_ρ g₁ > 0`; so `g` is a local change of coordinates which maps the side `ρ < 0` of the cut into the neck, and the collar chart is an immersion. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_a3271d1c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The polar coordinate `y = R e^{ρ + iφ}`. -/
def polarPoint (R : ℝ) (x : Pl) : ℂ := (R : ℂ) * Complex.exp (Jets.planeC x)

theorem polarPoint_hasFDerivAt (R : ℝ) (x : Pl) : HasFDerivAt (polarPoint R) ((polarPoint R x) • Jets.planeC) x := by
  have h := ((Complex.hasDerivAt_exp (Jets.planeC x)).complexToReal_fderiv.comp x Jets.planeC.hasFDerivAt).const_mul (R : ℂ)
  refine h.congr_fderiv ?_
  ext <;> simp [polarPoint, mul_comm, mul_left_comm]

theorem norm_polarPoint {R : ℝ} (hR : 0 < R) (x : Pl) : ‖polarPoint R x‖ = R * Real.exp x.1 := by
  rw [polarPoint, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
  simp [Jets.planeC_apply]

theorem polarPoint_re (R : ℝ) (x : Pl) : (polarPoint R x).re = R * (Real.exp x.1 * Real.cos x.2) := by simp [polarPoint, Jets.planeC_apply, Complex.exp_re]

/-- What is used of the coordinate change at the point `p` of the cut. -/
structure CutCoordinates (g : Pl → Pl) (s S : ℝ) (p : Pl) : Prop where
  smooth : ContDiffAt ℝ 3 g p
  cut : ∀ᶠ x in 𝓝 p, x.1 = 0 → g x = (s * S, x.2)
  along : ∀ᶠ x in 𝓝 p, x.1 = 0 → fderiv ℝ g x (0, 1) = (0, 1)
  across : ∀ᶠ x in 𝓝 p, 0 < s * (fderiv ℝ g x (1, 0)).1
  inner : ∀ᶠ x in 𝓝 p, x.1 < 0 → s * (g x).1 < S
  jacobian : ∀ᶠ x in 𝓝 p, planeJac g x ≠ 0

/-- A coordinate change that is the identity on the cut and preserves the sides at first order. -/
theorem cutCoordinates_of {g : Pl → Pl} {s S : ℝ} {p : Pl} (p0 : p.1 = 0) (hs : |s| = 1) (hg : ContDiffAt ℝ 3 g p) (cut : ∀ᶠ x in 𝓝 p, x.1 = 0 → g x = (s * S, x.2)) (h : 0 < s * (fderiv ℝ g p (1, 0)).1) : CutCoordinates g s S p := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have cd : ContinuousAt (fderiv ℝ g) p := (hg.fderiv_right (m := 2) (by norm_num)).continuousAt
  have ev := (hg.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)).eventually (by simp)
  have along : ∀ᶠ x in 𝓝 p, x.1 = 0 → fderiv ℝ g x (0, 1) = (0, 1) := by
    filter_upwards [eventually_eventually_nhds.mpr cut, ev] with x h1 h2 x0
    have l : HasDerivAt (fun t : ℝ => ((x.1, t) : Pl)) (0, 1) x.2 := (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    have d1 : HasDerivAt (fun t : ℝ => g (x.1, t)) (fderiv ℝ g x (0, 1)) x.2 := ((h2.differentiableAt (by norm_num)).hasFDerivAt (x := x)).comp_hasDerivAt x.2 l
    have d2 : HasDerivAt (fun t : ℝ => g (x.1, t)) (0, 1) x.2 := by
      refine ((hasDerivAt_const x.2 (s * S)).prodMk (hasDerivAt_id x.2)).congr_of_eventuallyEq ?_
      have c : Tendsto (fun t : ℝ => ((x.1, t) : Pl)) (𝓝 x.2) (𝓝 x) := (by fun_prop : Continuous fun t : ℝ => ((x.1, t) : Pl)).tendsto' _ _ rfl
      filter_upwards [c.eventually h1] with t ht using ht x0
    exact d1.unique d2
  have across : ∀ᶠ x in 𝓝 p, 0 < s * (fderiv ℝ g x (1, 0)).1 := (continuousAt_const.mul (cd.clm_apply continuousAt_const).fst).eventually (lt_mem_nhds h)
  refine ⟨hg, cut, along, across, ?_, ?_⟩
  · obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff_ball.mp (cut.and (across.and ev))
    filter_upwards [Metric.ball_mem_nhds p hr] with x hx x0
    have seg (t : ℝ) (ht : t ∈ Icc x.1 0) : ((t, x.2) : Pl) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq] at hx ⊢
      refine lt_of_le_of_lt (max_le_max ?_ le_rfl) hx
      rw [p0, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_nonpos ht.2, abs_of_neg x0]
      linarith [ht.1]
    have d (t : ℝ) (ht : t ∈ Icc x.1 0) : HasDerivAt (fun t : ℝ => s * (g (t, x.2)).1) (s * (fderiv ℝ g (t, x.2) (1, 0)).1) t := by
      have l : HasDerivAt (fun t : ℝ => ((t, x.2) : Pl)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x.2)
      have k := (((sub _ (seg t ht)).2.2.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t l
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t k).const_mul s
    have mono := strictMonoOn_of_deriv_pos (convex_Icc x.1 0) (fun t ht => (d t ht).continuousAt.continuousWithinAt) fun t ht => by
      have ht' := interior_subset ht
      rw [(d t ht').deriv]
      exact (sub _ (seg t ht')).2.1
    have k := mono (left_mem_Icc.mpr x0.le) (right_mem_Icc.mpr x0.le) x0
    have e := (sub _ (seg 0 (right_mem_Icc.mpr x0.le))).1 rfl
    simp only [e, ← mul_assoc, ss, one_mul] at k
    exact k
  · have cj : ContinuousAt (planeJac g) p :=
      ((cd.clm_apply continuousAt_const).fst.mul (cd.clm_apply continuousAt_const).snd).sub ((cd.clm_apply continuousAt_const).snd.mul (cd.clm_apply continuousAt_const).fst)
    refine cj.eventually_ne ?_
    have e := along.self_of_nhds p0
    simp only [planeJac, e, mul_one, mul_zero, sub_zero]
    exact fun z => by rw [z, mul_zero] at h; exact lt_irrefl _ h

/-- **The derivative of the coordinate change across the cut.** `W` is the collar chart in the plane of the centre. -/
theorem ringInverse_across {a s R : ℝ} (ha : 0 < a) (haR : a < R) (hs : |s| = 1) {W : ℂ → ℂ} {p : Pl} (p0 : p.1 = 0) (hp : |p.2| < Real.pi / 2) (hW : DifferentiableAt ℝ W (polarPoint R p)) (fix : W (polarPoint R p) = polarPoint R p)
    (close : ‖fderiv ℝ W (polarPoint R p) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) : 0 < s * (fderiv ℝ (fun x => ringInverse a s (W (polarPoint R x))) p (1, 0)).1 := by
  have hR : 0 < R := ha.trans haR
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  set y := polarPoint R p with hy
  have ny : ‖y‖ = R := by rw [hy, norm_polarPoint hR, p0]; simp
  have y0 : y ≠ 0 := norm_pos_iff.mp (ny ▸ hR)
  have slit : y ∈ Complex.slitPlane := Or.inl (by
    rw [hy, polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hp).1, (abs_lt.mp hp).2⟩)))
  have l : HasDerivAt (fun t : ℝ => ((t, p.2) : Pl)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have dy : HasDerivAt (fun t : ℝ => polarPoint R (t, p.2)) y p.1 := by
    have := (polarPoint_hasFDerivAt R p).comp_hasDerivAt p.1 l
    refine this.congr_deriv ?_
    have e : Jets.planeC (1, 0) = 1 := by apply Complex.ext <;> simp [Jets.planeC_apply]
    change y * Jets.planeC (1, 0) = y
    rw [e, mul_one]
  have dw : HasDerivAt (fun t : ℝ => W (polarPoint R (t, p.2))) (fderiv ℝ W y y) p.1 := hW.hasFDerivAt.comp_hasDerivAt p.1 dy
  have e0 : W (polarPoint R (p.1, p.2)) = y := fix
  have dg : DifferentiableAt ℝ (fun x => ringInverse a s (W (polarPoint R x))) p := by
    have r : DifferentiableAt ℝ (ringInverse a s) (W (polarPoint R p)) := by
      rw [fix]
      exact (ringInverse_contDiffAt (n := 1) ha (by rw [ny]; exact haR) slit).differentiableAt (by norm_num)
    exact r.comp p (hW.comp p (polarPoint_hasFDerivAt R p).differentiableAt)
  have k1 : HasDerivAt (fun t : ℝ => (ringInverse a s (W (polarPoint R (t, p.2)))).1) (fderiv ℝ (fun x => ringInverse a s (W (polarPoint R x))) p (1, 0)).1 p.1 := by
    have h1 : HasDerivAt (fun t : ℝ => ringInverse a s (W (polarPoint R (t, p.2)))) (fderiv ℝ (fun x => ringInverse a s (W (polarPoint R x))) p (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt (l := fun x => ringInverse a s (W (polarPoint R x))) (f := fun t : ℝ => ((t, p.2) : Pl)) p.1 dg.hasFDerivAt l
    exact h1.fst
  -- the derivative of the norm
  have i1 : R ^ 2 / 2 ≤ inner ℝ y (fderiv ℝ W y y) := by
    have a1 := (fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le close y
    have a2 : fderiv ℝ W y y = y + (fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ) y := by simp
    have a3 := (abs_le.mp ((abs_real_inner_le_norm y ((fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ) y)).trans (mul_le_mul_of_nonneg_left a1 (norm_nonneg y)))).1
    rw [a2, inner_add_right, real_inner_self_eq_norm_sq]
    rw [ny] at a3 ⊢
    nlinarith
  have dn : HasDerivAt (fun t : ℝ => ‖W (polarPoint R (t, p.2))‖) (inner ℝ y (fderiv ℝ W y y) / R) p.1 := by
    have h1 := dw.norm_sq.sqrt (by rw [e0, ny]; positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h1
    refine h1.congr_deriv ?_
    rw [e0, ny]
    field_simp
  have q : 1 < ‖W (polarPoint R (p.1, p.2))‖ / a := by rw [e0, ny]; exact (one_lt_div ha).mpr haR
  have k2 := ((Real.hasDerivAt_arcosh (show _ ∈ Ioi (1 : ℝ) from q)).comp p.1 (dn.div_const a)).const_mul s
  rw [k1.unique k2, ← mul_assoc, ss, one_mul]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))) (div_pos (div_pos ?_ hR) ha)
  have : 0 < R ^ 2 / 2 := by positivity
  linarith


end Steklov.Realization.Nonlinear
