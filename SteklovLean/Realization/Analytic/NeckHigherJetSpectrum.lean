module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Analytic.Holder.CircleOrthogonality
public import SteklovLean.Realization.Analytic.NeckAngularModes

@[expose] public section

/-! # The canonical H² solution has genuinely only higher angular modes
The intrinsic Fourier condition uses arbitrary continuous radial tests.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory

theorem realCirclePair_low_moment_zero (m : ℕ) (hm : 2 ≤ m) (c d : ℝ)
    (n : Fin 2) (sine : Bool) :
    angularMoment (2 * Real.pi) (realCirclePair (2 * Real.pi) m c d) sine (n.val : ℤ) = 0 := by
  rw [angularMoment_fourierCoeff (2 * Real.pi) (continuous_realCirclePair _ _ _ _)]
  unfold realCirclePair
  rw [fourierCoeff_real_mode_pair]
  have hn : (n.val : ℤ) ≠ (m : ℤ) := by omega
  have hn' : (n.val : ℤ) ≠ -(m : ℤ) := by omega
  simp only [hn, hn', ite_false, mul_zero, add_zero]
  cases sine <;> simp


end Steklov.Realization.Analytic.Neck
