module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.NeckAngularModes
public import SteklovLean.Realization.Analytic.NeckFiniteDirichletHolderError

@[expose] public section

/-! # Actual coefficient linearity for the reconstructed boundary error -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory

theorem angularMoment_continuous_add (f g : C(AddCircle (2 * Real.pi), ℝ)) (sine : Bool) (n : ℤ) :
    angularMoment (2 * Real.pi) (f + g) sine n =
      angularMoment (2 * Real.pi) f sine n + angularMoment (2 * Real.pi) g sine n := by
  unfold angularMoment
  change (∫ θ : AddCircle (2 * Real.pi), realAngularMode (2 * Real.pi) sine n θ * (f θ + g θ) ∂AddCircle.haarAddCircle) = _
  simp_rw [mul_add]
  have hc := continuous_realAngularMode sine n
  exact integral_add ((hc.mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem angularMoment_continuous_smul (f : C(AddCircle (2 * Real.pi), ℝ)) (c : ℝ) (sine : Bool) (n : ℤ) :
    angularMoment (2 * Real.pi) (c • f) sine n = c * angularMoment (2 * Real.pi) f sine n := by
  unfold angularMoment
  change (∫ θ : AddCircle (2 * Real.pi), realAngularMode (2 * Real.pi) sine n θ * (c * f θ) ∂AddCircle.haarAddCircle) = _
  simp_rw [show ∀ θ : AddCircle (2 * Real.pi), realAngularMode (2 * Real.pi) sine n θ * (c * f θ) =
    c * (realAngularMode (2 * Real.pi) sine n θ * f θ) by intro θ; ring]
  exact integral_const_mul _ _

theorem modeDirichletErrorCoefficient_eq {S : ℝ} (hS : 0 < S) {n : ℕ} (hn : 2 ≤ n)
    (right : Bool) (a b : ℝ) :
    modeDirichletErrorCoefficient right n S a b =
      if right then (modeDNDiagonal (n : ℝ) S - (n : ℝ)) * b - modeDNCoupling (n : ℝ) S * a
      else (modeDNDiagonal (n : ℝ) S - (n : ℝ)) * a - modeDNCoupling (n : ℝ) S * b := by
  cases right <;> simp only [modeDirichletErrorCoefficient, Bool.false_eq_true, ite_false, ite_true]
  · rw [modeDN_left (by exact_mod_cast hn) hS]
    ring
  · rw [modeDN_right (by exact_mod_cast hn) hS]
    ring

theorem modeDirichletErrorCoefficient_add {S : ℝ} (hS : 0 < S) {n : ℕ} (hn : 2 ≤ n)
    (right : Bool) (a b c d : ℝ) :
    modeDirichletErrorCoefficient right n S (a + c) (b + d) =
      modeDirichletErrorCoefficient right n S a b + modeDirichletErrorCoefficient right n S c d := by
  simp only [modeDirichletErrorCoefficient_eq hS hn]
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem modeDirichletErrorCoefficient_smul {S : ℝ} (hS : 0 < S) {n : ℕ} (hn : 2 ≤ n)
    (right : Bool) (c a b : ℝ) :
    modeDirichletErrorCoefficient right n S (c * a) (c * b) = c * modeDirichletErrorCoefficient right n S a b := by
  simp only [modeDirichletErrorCoefficient_eq hS hn]
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

end Steklov.Realization.Analytic.Neck
