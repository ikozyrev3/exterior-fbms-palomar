module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import SteklovLean.Realization.Analytic.Holder.CircleMoments

@[expose] public section

/-! # Actual finite angular DtN error, before Hölder reconstruction
The bound is pointwise and sums the already proved scalar two-end errors.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem abs_realAngularMode_le_one (sine : Bool) (n : ℤ) (θ : AddCircle (2 * Real.pi)) :
    |realAngularMode (2 * Real.pi) sine n θ| ≤ 1 := by
  cases sine
  · exact abs_circleCosine_le_one _ _ _
  · exact abs_circleSine_le_one _ _ _


end Steklov.Realization.Analytic.Neck
