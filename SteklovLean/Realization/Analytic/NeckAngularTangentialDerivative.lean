module

public import SteklovLean.Realization.Analytic.Holder.CircleDerivatives
public import SteklovLean.Realization.Analytic.NeckAngularRadialDerivative

@[expose] public section

/-! # Actual angular first derivative of the higher-mode sum
For α>0 the source-derived majorant makes the angular derivative series
uniformly convergent on the closed cylinder. Coordinate differentiation is
proved on the real lift of the angular circle. No second derivatives or full
C²,α cylinder inverse are asserted.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem angularParticularMode_frequency_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : AngularSource S α) (sine : Bool) (n : ℕ) (hn : 2 ≤ n) (t : Set.Icc (-S) S) :
    (n : ℝ) * |angularParticularMode hS.le q sine n t| ≤
      2 * (‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ)) / (n : ℝ) := by
  have hk : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < n := by linarith
  have hd : 0 < (n : ℝ) ^ 2 - 2 := by nlinarith
  have hQ : 0 ≤ ‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ) :=
    mul_nonneg (norm_nonneg q) (Real.rpow_nonneg (by positivity) _)
  have h := mul_le_mul_of_nonneg_left (angularParticularMode_bound hS q sine n hn t) hk0.le
  apply h.trans
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hd hk0).2
  nlinarith [mul_nonneg hQ (show 0 ≤ (n : ℝ) ^ 2 - 4 by nlinarith)]

def higherAngularTangentialDerivativeTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (n : ℕ) (p : AngularCylinder S) : ℝ :=
  -((n + 2 : ℕ) : ℝ) * angularParticularMode hS q false (n + 2) p.1 *
      circleSine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2 +
    ((n + 2 : ℕ) : ℝ) * angularParticularMode hS q true (n + 2) p.1 *
      circleCosine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2

theorem higherAngularTangentialDerivativeTerm_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : AngularSource S α) (n : ℕ) (p : AngularCylinder S) :
    ‖higherAngularTangentialDerivativeTerm hS.le q n p‖ ≤ higherAngularDerivativeMajorant q n := by
  have hk : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc := angularParticularMode_frequency_bound hS q false (n + 2) (by omega) p.1
  have hs := angularParticularMode_frequency_bound hS q true (n + 2) (by omega) p.1
  have h1 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
    (mul_nonneg hk (abs_nonneg (angularParticularMode hS.le q false (n + 2) p.1)))
  have h2 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
    (mul_nonneg hk (abs_nonneg (angularParticularMode hS.le q true (n + 2) p.1)))
  have hQ : 0 ≤ (‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (norm_nonneg q) (Real.rpow_nonneg (by positivity) _)) hk
  rw [Real.norm_eq_abs, higherAngularTangentialDerivativeTerm]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ ((n + 2 : ℕ) : ℝ) * |angularParticularMode hS.le q false (n + 2) p.1| +
        ((n + 2 : ℕ) : ℝ) * |angularParticularMode hS.le q true (n + 2) p.1| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hk]
      exact add_le_add (by simpa only [mul_one] using h1) (by simpa only [mul_one] using h2)
    _ ≤ 2 * (‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ) +
        2 * (‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ) := add_le_add hc hs
    _ = 4 * ((‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ)) := by ring
    _ ≤ 14 * ((‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 14) hQ
    _ = _ := by unfold higherAngularDerivativeMajorant; ring

theorem continuous_higherAngularTangentialDerivativeTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (n : ℕ) : Continuous (higherAngularTangentialDerivativeTerm hS q n) := by
  have hc := (angularParticularMode_c2 hS q false (n + 2) (by omega)).continuous
  have hs := (angularParticularMode_c2 hS q true (n + 2) (by omega)).continuous
  have ht : Continuous (fun p : AngularCylinder S => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.mul (hc.comp ht)).mul ((continuous_circleSine _ _).comp continuous_snd)).add
    ((continuous_const.mul (hs.comp ht)).mul ((continuous_circleCosine _ _).comp continuous_snd))

def higherAngularTangentialDerivativeSum {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (p : AngularCylinder S) : ℝ := ∑' n, higherAngularTangentialDerivativeTerm hS q n p


theorem continuous_higherAngularTangentialDerivativeSum {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : AngularSource S α) :
    Continuous (higherAngularTangentialDerivativeSum hS.le q) :=
  continuous_tsum (continuous_higherAngularTangentialDerivativeTerm _ q)
    (summable_higherAngularDerivativeMajorant hα q) (higherAngularTangentialDerivativeTerm_bound hS q)

theorem hasDerivAt_higherAngularTangentialTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (n : ℕ) (σ : Set.Icc (-S) S) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => higherAngularTerm hS q n (σ, (t : AddCircle (2 * Real.pi))))
      (higherAngularTangentialDerivativeTerm hS q n (σ, (θ : AddCircle (2 * Real.pi)))) θ := by
  apply (((hasDerivAt_unitCircleCosine ((n + 2 : ℕ) : ℤ) θ).const_mul
    (angularParticularMode hS q false (n + 2) σ)).add
    ((hasDerivAt_unitCircleSine ((n + 2 : ℕ) : ℤ) θ).const_mul
      (angularParticularMode hS q true (n + 2) σ))).congr_deriv
  simp only [Int.cast_natCast]
  unfold higherAngularTangentialDerivativeTerm
  ring

theorem hasDerivAt_higherAngularTangentialSum {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : AngularSource S α) (σ : Set.Icc (-S) S) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => higherAngularSum hS.le q (σ, (t : AddCircle (2 * Real.pi))))
      (higherAngularTangentialDerivativeSum hS.le q (σ, (θ : AddCircle (2 * Real.pi)))) θ := by
  apply hasDerivAt_tsum (summable_higherAngularDerivativeMajorant hα q)
    (fun n t => hasDerivAt_higherAngularTangentialTerm hS.le q n σ t)
    (fun n t => higherAngularTangentialDerivativeTerm_bound hS q n (σ, (t : AddCircle (2 * Real.pi))))
    (summable_higherAngularTerm hS q (σ, (0 : AddCircle (2 * Real.pi)))) θ

theorem higherAngularTangentialDerivativeSum_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : AngularSource S α) (p : AngularCylinder S) :
    |higherAngularTangentialDerivativeSum hS.le q p| ≤ ∑' n, higherAngularDerivativeMajorant q n :=
  tsum_of_norm_bounded (summable_higherAngularDerivativeMajorant hα q).hasSum
    (fun n => higherAngularTangentialDerivativeTerm_bound hS q n p)


theorem higherAngularTangentialDerivativeSum_uniform_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : AngularSource S α) (p : AngularCylinder S) :
    |higherAngularTangentialDerivativeSum hS.le q p| ≤ higherAngularRadialC1Constant α * ‖q‖ :=
  (higherAngularTangentialDerivativeSum_bound hS hα q p).trans_eq (tsum_higherAngularDerivativeMajorant q)


end Steklov.Realization.Analytic.Neck
