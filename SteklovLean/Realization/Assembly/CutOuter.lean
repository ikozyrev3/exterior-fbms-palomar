module

public import SteklovLean.Realization.Nonlinear.CutSides

@[expose] public section

/-! **The outer side at the closed half cut**: near every point of the closed cut, `cutChange` maps the points with `ρ > 0` out of the neck. This is the converse of `cutChange_inner`. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_1c64dd8c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- `W` is close to the identity and fixes the cut; so it maps the points outside the cut out of the disc. -/
theorem norm_ge_of_close {W : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (cl : ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (fix : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → W (polarPoint R (0, ψ)) = polarPoint R (0, ψ)) {x : Pl} (h2 : |x.2| < Real.pi / 2) (h1 : 0 ≤ x.1) (h3 : Real.exp x.1 < 7 / 4) : R * (1 + Real.exp x.1) / 2 ≤ ‖W (polarPoint R x)‖ := by
  let y₁ := polarPoint R (0, x.2)
  let y₀ := polarPoint R x
  have n1 : ‖y₁‖ = R := by change ‖polarPoint R (0, x.2)‖ = R; rw [norm_polarPoint hR]; simp
  have e1 : 1 ≤ Real.exp x.1 := Real.one_le_exp h1
  have sc : y₀ = (Real.exp x.1 : ℝ) • y₁ := by
    change (R : ℂ) * Complex.exp (Jets.planeC x) = (Real.exp x.1 : ℝ) • ((R : ℂ) * Complex.exp (Jets.planeC (0, x.2)))
    rw [Jets.planeC_apply, Jets.planeC_apply, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.real_smul]
    push_cast
    simp
    ring
  have re1 : 0 < y₁.re := by
    change 0 < (polarPoint R (0, x.2)).re
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp h2).1, (abs_lt.mp h2).2⟩))
  -- the segment on the ray
  let A : Set ℂ := (fun t : ℝ => t • y₁) '' Icc 1 (Real.exp x.1)
  have cA : Convex ℝ A := (convex_Icc _ _).is_linear_image ⟨fun a b => add_smul a b y₁, fun a b => by simp [mul_smul]⟩
  have good : ∀ y ∈ A, DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
    rintro _ ⟨t, ht, rfl⟩
    have t0 : 0 < t := by linarith [ht.1]
    have n : ‖t • y₁‖ = t * R := by rw [norm_smul, Real.norm_of_nonneg t0.le, n1]
    refine cl _ ?_ (by rw [n]; nlinarith [ht.1]) (by rw [n]; nlinarith [ht.2])
    rw [Complex.smul_re, smul_eq_mul]; exact mul_pos t0 re1
  have k := cA.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => W y - y) (f' := fun y => fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ) (C := 1 / 2)
    (fun y hy => ((good y hy).1.hasFDerivAt.sub (hasFDerivAt_id y)).hasFDerivWithinAt) (fun y hy => (good y hy).2) (x := y₁) (y := y₀) ⟨1, ⟨le_rfl, e1⟩, one_smul _ _⟩ ⟨Real.exp x.1, ⟨e1, le_rfl⟩, sc.symm⟩
  have f1 : W y₁ = y₁ := fix _ h2
  simp only [f1, sub_self, sub_zero] at k
  have d : ‖y₀ - y₁‖ = (Real.exp x.1 - 1) * R := by
    have : y₀ - y₁ = (Real.exp x.1 - 1) • y₁ := by rw [sc, sub_smul, one_smul]
    rw [this, norm_smul, n1, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have n0 : ‖y₀‖ = Real.exp x.1 * R := by rw [sc, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, n1]
  have t := norm_le_norm_add_norm_sub (W y₀) y₀
  rw [d] at k
  change _ ≤ ‖W y₀‖
  nlinarith

/-- **Near the closed cut the points with `ρ > 0` are not in the closed neck.** -/
theorem cutChange_outer {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a s S R : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hs : |s| = 1) (hR : 0 < R) (cut : a * Real.cosh S = R)
    (cl : ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → DifferentiableAt ℝ (fun y => planeProj (L.symm (Z y))) y ∧ ‖fderiv ℝ (fun y => planeProj (L.symm (Z y))) y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (fix : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → planeProj (L.symm (Z (polarPoint R (0, ψ)))) = polarPoint R (0, ψ)) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (sg : ContDiffWithinAt ℝ 2 (cutChange L a s R Z) {x | |x.2| ≤ Real.pi / 2} (0, φ)) :
    ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), 0 < x.1 → S < s * (cutChange L a s R Z x).1 := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  let D : Set Pl := {x | |x.2| ≤ Real.pi / 2}
  have big {e : ℝ} (he : 1 ≤ e) : 1 ≤ R * (1 + e) / 2 / a := by
    rw [le_div_iff₀ ha, one_mul]
    have : a ≤ R := by rw [← cut]; exact le_mul_of_one_le_right ha.le (Real.one_le_cosh S)
    nlinarith
  have inn {x : Pl} (h2 : |x.2| < Real.pi / 2) (h1 : 0 < x.1) (h3 : Real.exp x.1 < 7 / 4) : Real.arcosh (R * (1 + Real.exp x.1) / 2 / a) ≤ s * (cutChange L a s R Z x).1 := by
    have k := norm_ge_of_close (W := fun y => planeProj (L.symm (Z y))) hR cl fix h2 h1.le h3
    change _ ≤ s * (s * Real.arcosh (‖planeProj (L.symm (Z (polarPoint R x)))‖ / a))
    rw [← mul_assoc, ss, one_mul]
    have b := big (Real.one_le_exp h1.le)
    have q : R * (1 + Real.exp x.1) / 2 / a ≤ ‖planeProj (L.symm (Z (polarPoint R x)))‖ / a := div_le_div_of_nonneg_right k ha.le
    exact (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr q
  have ev := sg.eventually (by simp)
  rw [insert_eq_of_mem (show ((0, φ) : Pl) ∈ D from hφ)] at ev
  have e2 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Real.exp x.1 < 7 / 4 := (by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (by simp; norm_num))
  filter_upwards [ev, nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with x h1 h2 xD x0
  have xD' : |x.2| ≤ Real.pi / 2 := xD
  have hp := Real.pi_pos
  have t0 : Tendsto (fun t : ℝ => ((x.1, t * x.2) : Pl)) (𝓝[Ioo 0 1] 1) (𝓝[D] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun t : ℝ => ((x.1, t * x.2) : Pl)).tendsto' 1 x (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change |t * x.2| ≤ _
      rw [abs_mul, abs_of_pos ht.1]
      nlinarith [ht.1, ht.2, abs_nonneg x.2]
  have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num)]; exact ⟨zero_le_one, le_rfl⟩)
  have lim := ((h1.continuousWithinAt.tendsto.comp t0).fst_nhds).const_mul s
  have e1 : 1 < Real.exp x.1 := Real.one_lt_exp_iff.mpr x0
  have lt : S < Real.arcosh (R * (1 + Real.exp x.1) / 2 / a) := by
    have b := big e1.le
    rw [← Real.arcosh_cosh hS]
    refine (Real.arcosh_lt_arcosh (Real.cosh_pos S) (by linarith)).mpr ?_
    rw [lt_div_iff₀ ha, mul_comm, cut]
    nlinarith
  refine lt.trans_le (ge_of_tendsto lim ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine inn (x := (x.1, t * x.2)) ?_ x0 h2
  change |t * x.2| < _
  rw [abs_mul, abs_of_pos ht.1]
  nlinarith [ht.1, ht.2, abs_nonneg x.2]


end Steklov.Realization.Nonlinear
