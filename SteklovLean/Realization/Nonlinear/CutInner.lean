module

public import SteklovLean.Realization.Nonlinear.CutSides

@[expose] public section

/-! **The side of the neck at the end points of a half cut**: near every point of the closed cut, `cutChange` maps the points with `ρ ≤ 0` into the closed neck. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_d4c0add9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem arcosh_le_of_le_cosh {z S : ℝ} (hS : 0 ≤ S) (h0 : 0 ≤ z) (h : z ≤ Real.cosh S) : Real.arcosh z ≤ S := by
  rcases le_or_gt 1 z with h1 | h1
  · rw [← Real.arcosh_cosh hS]
    exact (Real.arcosh_le_arcosh (by linarith) (Real.cosh_pos S)).mpr h
  · have : √(z ^ 2 - 1) = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
    rw [Real.arcosh, this, add_zero]
    exact (Real.log_nonpos h0 h1.le).trans hS

/-- `W` is close to the identity and fixes the cut; so it maps the points inside the cut into the disc. -/
theorem norm_le_of_close {W : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (cl : ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (fix : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → W (polarPoint R (0, ψ)) = polarPoint R (0, ψ)) {x : Pl} (h2 : |x.2| < Real.pi / 2) (h1 : x.1 ≤ 0) (h3 : 3 / 4 < Real.exp x.1) : ‖W (polarPoint R x)‖ ≤ R := by
  let y₁ := polarPoint R (0, x.2)
  let y₀ := polarPoint R x
  have n1 : ‖y₁‖ = R := by change ‖polarPoint R (0, x.2)‖ = R; rw [norm_polarPoint hR]; simp
  have e1 : Real.exp x.1 ≤ 1 := Real.exp_le_one_iff.mpr h1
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
  let A : Set ℂ := (fun t : ℝ => t • y₁) '' Icc (Real.exp x.1) 1
  have cA : Convex ℝ A := (convex_Icc _ _).is_linear_image ⟨fun a b => add_smul a b y₁, fun a b => by simp [mul_smul]⟩
  have good : ∀ y ∈ A, DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
    rintro _ ⟨t, ht, rfl⟩
    have t0 : 0 < t := by linarith [ht.1]
    have n : ‖t • y₁‖ = t * R := by rw [norm_smul, Real.norm_of_nonneg t0.le, n1]
    refine cl _ ?_ (by rw [n]; nlinarith [ht.1]) (by rw [n]; nlinarith [ht.2])
    rw [Complex.smul_re, smul_eq_mul]; exact mul_pos t0 re1
  have k := cA.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => W y - y) (f' := fun y => fderiv ℝ W y - ContinuousLinearMap.id ℝ ℂ) (C := 1 / 2)
    (fun y hy => ((good y hy).1.hasFDerivAt.sub (hasFDerivAt_id y)).hasFDerivWithinAt) (fun y hy => (good y hy).2) (x := y₁) (y := y₀) ⟨1, ⟨e1, le_rfl⟩, one_smul _ _⟩ ⟨Real.exp x.1, ⟨le_rfl, e1⟩, sc.symm⟩
  have f1 : W y₁ = y₁ := fix _ h2
  simp only [f1, sub_self, sub_zero] at k
  have d : ‖y₀ - y₁‖ = (1 - Real.exp x.1) * R := by
    have : y₀ - y₁ = (Real.exp x.1 - 1) • y₁ := by rw [sc, sub_smul, one_smul]
    rw [this, norm_smul, n1, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have n0 : ‖y₀‖ = Real.exp x.1 * R := by rw [sc, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, n1]
  have t := norm_le_norm_add_norm_sub' (W y₀) y₀
  rw [d] at k
  change ‖W y₀‖ ≤ R
  nlinarith

/-- **Near the closed cut the points with `ρ ≤ 0` are in the closed neck.** -/
theorem cutChange_inner {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a s S R : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hs : |s| = 1) (hR : 0 < R) (cut : a * Real.cosh S = R)
    (cl : ∀ y : ℂ, 0 < y.re → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → DifferentiableAt ℝ (fun y => planeProj (L.symm (Z y))) y ∧ ‖fderiv ℝ (fun y => planeProj (L.symm (Z y))) y - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (fix : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → planeProj (L.symm (Z (polarPoint R (0, ψ)))) = polarPoint R (0, ψ)) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (sg : ContDiffWithinAt ℝ 2 (cutChange L a s R Z) {x | |x.2| ≤ Real.pi / 2} (0, φ)) :
    ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), x.1 ≤ 0 → s * (cutChange L a s R Z x).1 ≤ S := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  let D : Set Pl := {x | |x.2| ≤ Real.pi / 2}
  have inn {x : Pl} (h2 : |x.2| < Real.pi / 2) (h1 : x.1 ≤ 0) (h3 : 3 / 4 < Real.exp x.1) : s * (cutChange L a s R Z x).1 ≤ S := by
    have k := norm_le_of_close (W := fun y => planeProj (L.symm (Z y))) hR cl fix h2 h1 h3
    change s * (s * Real.arcosh (‖planeProj (L.symm (Z (polarPoint R x)))‖ / a)) ≤ S
    rw [← mul_assoc, ss, one_mul]
    refine arcosh_le_of_le_cosh hS (by positivity) ?_
    rw [div_le_iff₀ ha, mul_comm, cut]
    exact k
  have ev := sg.eventually (by simp)
  rw [insert_eq_of_mem (show ((0, φ) : Pl) ∈ D from hφ)] at ev
  have e2 : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 3 / 4 < Real.exp x.1 := (by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (lt_mem_nhds (by simp; norm_num))
  filter_upwards [ev, nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with x h1 h2 xD x0
  -- approximation by interior points of the strip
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
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine inn (x := (x.1, t * x.2)) ?_ x0 h2
  change |t * x.2| < _
  rw [abs_mul, abs_of_pos ht.1]
  nlinarith [ht.1, ht.2, abs_nonneg x.2]


end Steklov.Realization.Nonlinear
