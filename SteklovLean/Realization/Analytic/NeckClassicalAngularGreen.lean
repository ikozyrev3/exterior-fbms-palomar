module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import SteklovLean.Realization.Analytic.Holder.CircleParametricSynthesis
public import SteklovLean.Realization.Analytic.Holder.CircleWeakSecond
public import SteklovLean.Realization.Analytic.NeckAngularModes

@[expose] public section

/-! # Actual angular second Green identity for a real harmonic mode -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory

theorem circle_mode_second_green (n : ℕ) (a : ℝ) (sine : Bool)
    (P A Q : C(AddCircle (2 * Real.pi), ℝ))
    (hP : ∀ t : ℝ, HasDerivAt (fun x : ℝ => P (x : AddCircle (2 * Real.pi)))
      (A (t : AddCircle (2 * Real.pi))) t)
    (hA : ∀ t : ℝ, HasDerivAt (fun x : ℝ => A (x : AddCircle (2 * Real.pi)))
      (Q (t : AddCircle (2 * Real.pi))) t) :
    (∫ θ, (a * realAngularMode (2 * Real.pi) sine (n : ℤ) θ) * Q θ ∂AddCircle.haarAddCircle) =
      ∫ θ, (-(n : ℝ) ^ 2 * (a * realAngularMode (2 * Real.pi) sine (n : ℤ) θ)) * P θ ∂AddCircle.haarAddCircle := by
  have h := circle_pair_second_green n (if sine then 0 else a) (if sine then a else 0) P A Q hP hA
  convert! h using 1
  all_goals
    apply integral_congr_ae
    filter_upwards with θ
    cases sine <;> simp only [realCirclePair, realAngularMode, Bool.false_eq_true, ite_false, ite_true] <;> ring

end Steklov.Realization.Analytic.Neck
