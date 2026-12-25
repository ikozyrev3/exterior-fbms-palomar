module

public import SteklovLean.Realization.Nonlinear.CutSides

@[expose] public section

/-! **The outer side of a half cut**: the points of the collar with `ρ > 0`, end points `φ = ±π/2` included, lie over points of radius greater than `R`; so they are not points of the neck `|σ| ≤ S`. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_4b86e27d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem polarPoint_scale (R : ℝ) (x : Pl) : polarPoint R x = (Real.exp x.1 : ℝ) • polarPoint R (0, x.2) := by
  change (R : ℂ) * Complex.exp (Jets.planeC x) = (Real.exp x.1 : ℝ) • ((R : ℂ) * Complex.exp (Jets.planeC (0, x.2)))
  rw [Jets.planeC_apply, Jets.planeC_apply, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.real_smul]
  push_cast
  simp
  ring

/-- `W` is close to the identity and fixes the cut; it moves the points outside the cut by at most half their distance to the cut. -/
theorem close_outside {W : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (cl : ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (fix : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → W (polarPoint R (0, ψ)) = polarPoint R (0, ψ)) {x : Pl} (h2 : |x.2| < Real.pi / 2) (h1 : 0 ≤ x.1) (h3 : Real.exp x.1 < 7 / 4) : R * (1 + Real.exp x.1) / 2 ≤ ‖W (polarPoint R x)‖ := by
  let y₁ := polarPoint R (0, x.2)
  have n1 : ‖y₁‖ = R := by change ‖polarPoint R (0, x.2)‖ = R; rw [norm_polarPoint hR]; simp
  have e1 : 1 ≤ Real.exp x.1 := Real.one_le_exp h1
  have re1 : 0 < y₁.re := by
    change 0 < (polarPoint R (0, x.2)).re
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp h2).1, (abs_lt.mp h2).2⟩))
  let A : Set ℂ := (fun t : ℝ => t • y₁) '' Icc 1 (Real.exp x.1)
  have cA : Convex ℝ A := (convex_Icc _ _).is_linear_image ⟨fun a b => add_smul a b y₁, fun a b => by simp [mul_smul]⟩
  have good : ∀ y ∈ A, DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
    rintro _ ⟨t, ht, rfl⟩
    have t0 : 0 < t := by linarith [ht.1]
    have n : ‖t • y₁‖ = t * R := by rw [norm_smul, Real.norm_of_nonneg t0.le, n1]
    refine cl _ ?_ (by rw [n]; nlinarith [ht.1]) (by rw [n]; nlinarith [ht.2])
    rw [Complex.smul_re, smul_eq_mul]; exact mul_pos t0 re1
  have k := cA.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => W y - y) (f' := fun y => fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ) (C := 1 / 2)
    (fun y hy => ((good y hy).1.hasFDerivAt.sub (hasFDerivAt_id y)).hasFDerivWithinAt) (fun y hy => (good y hy).2) (x := y₁) (y := polarPoint R x) ⟨1, ⟨le_rfl, e1⟩, one_smul _ _⟩ ⟨Real.exp x.1, ⟨e1, le_rfl⟩, (polarPoint_scale R x).symm⟩
  have f1 : W y₁ = y₁ := fix _ h2
  simp only [f1, sub_self, sub_zero] at k
  have d : ‖polarPoint R x - y₁‖ = (Real.exp x.1 - 1) * R := by
    have : polarPoint R x - y₁ = (Real.exp x.1 - 1) • y₁ := by rw [polarPoint_scale, sub_smul, one_smul]
    rw [this, norm_smul, n1, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have n0 : ‖polarPoint R x‖ = Real.exp x.1 * R := by rw [polarPoint_scale, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact congrArg _ n1
  have t := norm_sub_norm_le (polarPoint R x) (W (polarPoint R x))
  rw [norm_sub_rev] at t
  rw [d] at k
  nlinarith

/-- The same on the closed half circle, by continuity. -/
theorem close_outside_closed {W : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (cl : ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (fix : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → W (polarPoint R (0, ψ)) = polarPoint R (0, ψ)) {x : Pl} (h2 : |x.2| ≤ Real.pi / 2) (h1 : 0 < x.1) (h3 : Real.exp x.1 < 7 / 4) (co : ContinuousWithinAt W (side true) (polarPoint R x)) : R < ‖W (polarPoint R x)‖ := by
  have lt : R < R * (1 + Real.exp x.1) / 2 := by nlinarith [Real.one_lt_exp_iff.mpr h1]
  refine lt.trans_le ?_
  have pi := Real.pi_pos
  let c : ℝ → Pl := fun t => (x.1, t * x.2)
  have cc : Continuous fun t => polarPoint R (c t) := by
    change Continuous fun t : ℝ => (R : ℂ) * Complex.exp (Jets.planeC (x.1, t * x.2))
    fun_prop
  have c1 : c 1 = x := Prod.ext rfl (one_mul _)
  have tc : Tendsto (fun t => polarPoint R (c t)) (𝓝[<] 1) (𝓝[side true] (polarPoint R x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := cc.tendsto 1
      simp only [c1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      change 0 ≤ (polarPoint R (c t)).re
      rw [polarPoint_re]
      have : |t * x.2| ≤ Real.pi / 2 := by rw [abs_mul, abs_of_pos ht.1]; nlinarith [abs_nonneg x.2, ht.2]
      exact mul_nonneg hR.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp this).1 (abs_le.mp this).2))
  refine ge_of_tendsto (co.tendsto.comp tc).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have : |t * x.2| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos ht.1]
    rcases (abs_nonneg x.2).eq_or_lt with z | z
    · rw [← z, mul_zero]; positivity
    · nlinarith [ht.2]
  exact close_outside hR cl fix (x := c t) this h1.le h3
end Steklov.Realization.Nonlinear
