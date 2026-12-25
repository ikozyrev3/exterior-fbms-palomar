module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! # Actual longitudinal first derivative of the higher-mode sum
For α>0, the source-derived derivative majorant is a convergent p-series.
The derivative series converges uniformly on the closed cylinder, is jointly
continuous there, and is the actual derivative of the ambient mode sum in
(-S,S). No second derivative series or full C²,α estimate is asserted.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def higherAngularRadialTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (n : ℕ) (θ : AddCircle (2 * Real.pi)) (σ : ℝ) : ℝ :=
  angularParticularMode hS q false (n + 2) σ * circleCosine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) θ +
    angularParticularMode hS q true (n + 2) σ * circleSine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) θ

def higherAngularRadialDerivativeTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (n : ℕ) (p : AngularCylinder S) : ℝ :=
  deriv (angularParticularMode hS q false (n + 2)) p.1 * circleCosine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2 +
    deriv (angularParticularMode hS q true (n + 2)) p.1 * circleSine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2

def higherAngularDerivativeMajorant {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) (n : ℕ) : ℝ :=
  14 * (‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ)

theorem angular_decay_div (C k : ℝ) (hk : 0 < k) (α : ℝ≥0) :
    (C * (Real.pi / k) ^ (α : ℝ)) / k =
      (C * Real.pi ^ (α : ℝ)) * (1 / k ^ (1 + (α : ℝ))) := by
  rw [Real.div_rpow Real.pi_pos.le hk.le, Real.rpow_add hk, Real.rpow_one]
  field_simp

theorem summable_higherAngularDerivativeMajorant {S : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : AngularSource S α) : Summable (higherAngularDerivativeMajorant q) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + (α : ℝ))) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have heq : higherAngularDerivativeMajorant q = fun n : ℕ =>
      (14 * ‖q‖ * Real.pi ^ (α : ℝ)) * (1 / ((n + 2 : ℕ) : ℝ) ^ (1 + (α : ℝ))) := by
    funext n
    unfold higherAngularDerivativeMajorant
    calc
      _ = ((14 * ‖q‖) * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ) := by ring
      _ = _ := angular_decay_div _ _ (by positivity) α
  rw [heq]
  exact ((summable_nat_add_iff 2).mpr hs).mul_left _

theorem higherAngularRadialDerivativeTerm_bound {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (n : ℕ) (p : AngularCylinder S) :
    ‖higherAngularRadialDerivativeTerm (show 0 ≤ S by linarith) q n p‖ ≤ higherAngularDerivativeMajorant q n := by
  have hc := angularParticularMode_deriv_bound hS q false (n + 2) (by omega) p.1
  have hs := angularParticularMode_deriv_bound hS q true (n + 2) (by omega) p.1
  have h1 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
    (abs_nonneg (deriv (angularParticularMode (show 0 ≤ S by linarith) q false (n + 2)) p.1))
  have h2 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2 * Real.pi) ((n + 2 : ℕ) : ℤ) p.2)
    (abs_nonneg (deriv (angularParticularMode (show 0 ≤ S by linarith) q true (n + 2)) p.1))
  rw [Real.norm_eq_abs, higherAngularRadialDerivativeTerm]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ |deriv (angularParticularMode (show 0 ≤ S by linarith) q false (n + 2)) p.1| +
        |deriv (angularParticularMode (show 0 ≤ S by linarith) q true (n + 2)) p.1| := by
      simp only [abs_mul]
      exact add_le_add (by simpa only [mul_one] using h1) (by simpa only [mul_one] using h2)
    _ ≤ 7 * (‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ) +
        7 * (‖q‖ * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ) := add_le_add hc hs
    _ = _ := by unfold higherAngularDerivativeMajorant; ring

theorem continuous_higherAngularRadialDerivativeTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (n : ℕ) : Continuous (higherAngularRadialDerivativeTerm hS q n) := by
  have hc := (angularParticularMode_c2 hS q false (n + 2) (by omega)).continuous_deriv (by norm_num)
  have hs := (angularParticularMode_c2 hS q true (n + 2) (by omega)).continuous_deriv (by norm_num)
  have ht : Continuous (fun p : AngularCylinder S => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((hc.comp ht).mul ((continuous_circleCosine _ _).comp continuous_snd)).add
    ((hs.comp ht).mul ((continuous_circleSine _ _).comp continuous_snd))

def higherAngularRadialDerivativeSum {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (p : AngularCylinder S) : ℝ := ∑' n, higherAngularRadialDerivativeTerm hS q n p


theorem continuous_higherAngularRadialDerivativeSum {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : AngularSource S α) :
    Continuous (higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q) :=
  continuous_tsum (continuous_higherAngularRadialDerivativeTerm _ q)
    (summable_higherAngularDerivativeMajorant hα q) (higherAngularRadialDerivativeTerm_bound hS q)

theorem hasDerivAt_higherAngularRadialTerm {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (n : ℕ) (θ : AddCircle (2 * Real.pi)) (σ : Set.Icc (-S) S) :
    HasDerivAt (higherAngularRadialTerm hS q n θ) (higherAngularRadialDerivativeTerm hS q n (σ, θ)) σ :=
  ((((angularParticularMode_c2 hS q false (n + 2) (by omega)).differentiable (by norm_num)) σ).hasDerivAt.mul_const _).add
    ((((angularParticularMode_c2 hS q true (n + 2) (by omega)).differentiable (by norm_num)) σ).hasDerivAt.mul_const _)


@[simp] theorem higherAngularRadialSum_on_cylinder {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) (p : AngularCylinder S) :
    (∑' n, higherAngularRadialTerm hS q n p.2 p.1) = higherAngularSum hS q p := rfl

/-- Termwise differentiation is justified by the source-derived summable
majorant and convergence at the waist. The assertion is on the open neck. -/
theorem hasDerivAt_higherAngularRadialSum {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : AngularSource S α) (θ : AddCircle (2 * Real.pi))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (-S) S) :
    HasDerivAt (fun t => ∑' n, higherAngularRadialTerm (show 0 ≤ S by linarith) q n θ t)
      (higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q (⟨σ, hσ.1.le, hσ.2.le⟩, θ)) σ := by
  let g' : ℕ → ℝ → ℝ := fun n t =>
    deriv (angularParticularMode (show 0 ≤ S by linarith) q false (n + 2)) t *
      circleCosine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) θ +
    deriv (angularParticularMode (show 0 ≤ S by linarith) q true (n + 2)) t *
      circleSine (2 * Real.pi) ((n + 2 : ℕ) : ℤ) θ
  have hd : ∀ n y, y ∈ Set.Ioo (-S) S →
      HasDerivAt (higherAngularRadialTerm (show 0 ≤ S by linarith) q n θ) (g' n y) y := by
    intro n y hy
    exact hasDerivAt_higherAngularRadialTerm _ q n θ ⟨y, hy.1.le, hy.2.le⟩
  have hb : ∀ n y, y ∈ Set.Ioo (-S) S → ‖g' n y‖ ≤ higherAngularDerivativeMajorant q n := by
    intro n y hy
    exact higherAngularRadialDerivativeTerm_bound hS q n (⟨y, hy.1.le, hy.2.le⟩, θ)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-S) S := by constructor <;> linarith
  have hs0 : Summable (fun n => higherAngularRadialTerm (show 0 ≤ S by linarith) q n θ 0) :=
    summable_higherAngularTerm (show 0 < S by linarith) q (⟨0, h0.1.le, h0.2.le⟩, θ)
  exact hasDerivAt_tsum_of_isPreconnected (summable_higherAngularDerivativeMajorant hα q)
    isOpen_Ioo (convex_Ioo (-S) S).isPreconnected hd hb h0 hs0 hσ

def higherAngularRadialC1Constant (α : ℝ≥0) : ℝ :=
  14 * Real.pi ^ (α : ℝ) * (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ (1 + (α : ℝ)))

theorem tsum_higherAngularDerivativeMajorant {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) :
    (∑' n, higherAngularDerivativeMajorant q n) = higherAngularRadialC1Constant α * ‖q‖ := by
  calc
    _ = ∑' n : ℕ, (14 * ‖q‖ * Real.pi ^ (α : ℝ)) *
        (1 / ((n + 2 : ℕ) : ℝ) ^ (1 + (α : ℝ))) := by
      apply tsum_congr
      intro n
      unfold higherAngularDerivativeMajorant
      calc
        _ = ((14 * ‖q‖) * (Real.pi / ((n + 2 : ℕ) : ℝ)) ^ (α : ℝ)) / ((n + 2 : ℕ) : ℝ) := by ring
        _ = _ := angular_decay_div _ _ (by positivity) α
    _ = higherAngularRadialC1Constant α * ‖q‖ := by
      rw [tsum_mul_left]
      unfold higherAngularRadialC1Constant
      ring

theorem higherAngularRadialDerivativeSum_bound {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : AngularSource S α) (p : AngularCylinder S) :
    |higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q p| ≤
      higherAngularRadialC1Constant α * ‖q‖ := by
  have hb := tsum_of_norm_bounded (summable_higherAngularDerivativeMajorant hα q).hasSum
    (fun n => higherAngularRadialDerivativeTerm_bound hS q n p)
  exact hb.trans_eq (tsum_higherAngularDerivativeMajorant q)

end Steklov.Realization.Analytic.Neck
