module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Tactic
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! Signed differences of actual nonparallel graph sections. Every domain
point is kept outside the original missing disks by a common transverse
coordinate. No intersection is a hypothesis. -/
noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite


/-- Actual first graph in ambient Euclidean three-space. -/
def horizontalEndGraphPoint (f : ℂ → ℝ) (z : ℂ) : ExteriorAmbient :=
  WithLp.toLp 2 ![z.re, z.im, f z]


end SteklovLean.Realization.Finite


