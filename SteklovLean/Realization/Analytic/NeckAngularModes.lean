module

public import SteklovLean.Realization.Analytic.Holder.CircleFourierDecay
public import SteklovLean.Realization.Analytic.NeckHigherDerivative

@[expose] public section

/-! # Scalar particular modes of a general angular Hölder source
The source lives on the actual finite cylinder [-S,S]×(ℝ/2πℤ). Its real
Fourier coefficients feed the constructed scalar Dirichlet solvers. Angular
Hölder regularity gives frequency-decaying sup bounds for these actual modes;
no coefficient summability or reconstructed cylinder solution is assumed.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

instance neckCirclePeriodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev AngularSource (S : ℝ) (α : ℝ≥0) :=
  Source (Set.Icc (-S) S × AddCircle (2 * Real.pi)) α

/-- false selects cosine and true selects sine; the constant mode is separate. -/
def angularSourceCoefficient {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) (sine : Bool) (n : ℕ) :
    Source (Set.Icc (-S) S) α :=
  if sine then sineSourceCLM (2 * Real.pi) α (n : ℤ) q else cosineSourceCLM (2 * Real.pi) α (n : ℤ) q

theorem angularSourceCoefficient_bound {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) (hn : n ≠ 0) (t : Set.Icc (-S) S) :
    |values (angularSourceCoefficient q sine n) t| ≤ ‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ) := by
  have heq : (2 * Real.pi) / (2 * (n : ℝ)) = Real.pi / (n : ℝ) := by
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  cases sine
  · simpa only [angularSourceCoefficient, Bool.false_eq_true, ite_false, heq] using
      cosineSourceCLM_value_decay (2 * Real.pi) q t n hn
  · simpa only [angularSourceCoefficient, ite_true, heq] using
      sineSourceCLM_value_decay (2 * Real.pi) q t n hn

def angularParticularMode {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) : ℝ → ℝ :=
  finiteModeSolution (n : ℝ) hS (values (angularSourceCoefficient q sine n)) 0 0

theorem angularParticularMode_c2 {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) (hn : 2 ≤ n) : ContDiff ℝ 2 (angularParticularMode hS q sine n) := by
  exact contDiff_two_finiteModeSolution (by exact_mod_cast hn) hS
    (values (angularSourceCoefficient q sine n)).continuous 0 0

theorem angularParticularMode_equation {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) (hn : 2 ≤ n) (t : Set.Icc (-S) S) :
    modeJacobi (n : ℝ) (angularParticularMode hS q sine n) t = values (angularSourceCoefficient q sine n) t :=
  finiteModeSolution_equation (by exact_mod_cast hn) hS
    (values (angularSourceCoefficient q sine n)).continuous 0 0 t

theorem angularParticularMode_boundary {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) (hn : 2 ≤ n) :
    angularParticularMode hS.le q sine n (-S) = 0 ∧ angularParticularMode hS.le q sine n S = 0 :=
  ⟨finiteModeSolution_left (by exact_mod_cast hn) hS _ 0 0,
    finiteModeSolution_right (by exact_mod_cast hn) hS _ 0 0⟩

theorem angularParticularMode_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) (hn : 2 ≤ n) (t : Set.Icc (-S) S) :
    |angularParticularMode hS.le q sine n t| ≤
      (‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ)) / ((n : ℝ) ^ 2 - 2) := by
  have hn0 : n ≠ 0 := by omega
  have hQ : 0 ≤ ‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ) :=
    mul_nonneg (norm_nonneg q) (Real.rpow_nonneg (by positivity) _)
  exact abs_finiteModeSolution_zero_boundary_le (by exact_mod_cast hn) hS hQ
    (values (angularSourceCoefficient q sine n)).continuous (angularSourceCoefficient_bound q sine n hn0) t

theorem angularParticularMode_deriv_bound {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (sine : Bool) (n : ℕ) (hn : 2 ≤ n) (t : Set.Icc (-S) S) :
    |deriv (angularParticularMode (show 0 ≤ S by linarith) q sine n) t| ≤
      7 * (‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ)) / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hQ : 0 ≤ ‖q‖ * (Real.pi / (n : ℝ)) ^ (α : ℝ) :=
    mul_nonneg (norm_nonneg q) (Real.rpow_nonneg (by positivity) _)
  exact abs_deriv_finiteModeSolution_zero_boundary_le (by exact_mod_cast hn) hS hQ
    (values (angularSourceCoefficient q sine n)).continuous (angularSourceCoefficient_bound q sine n hn0) t


end Steklov.Realization.Analytic.Neck
