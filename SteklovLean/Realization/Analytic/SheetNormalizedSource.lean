module

public import Mathlib
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! For lem:sheet: the paper normalizes sources by a scale function `𝔯`. A normalized source `q` with finite scaled norm gives
a source `λ² q/𝔯²` in the sense of `IsSheetSource`, and hence a particular solution of `𝔯² 𝓛 u = q`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_c177d9d9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The constant in the comparison. -/
def normalizedSourceConstant (κ Λ c0 : ℝ) : ℝ := κ ^ 2 + 6 * Λ * κ ^ 3 + 4 * κ ^ 2 * (κ + 3 * κ / c0)

theorem inv_sq_sub_le {x y u L : ℝ} (hu : 0 < u) (hL : 0 ≤ L) (hx : u ≤ x) (hy : u / 2 ≤ y) (h : |x - y| ≤ L) :
    |1 / x ^ 2 - 1 / y ^ 2| ≤ 6 * L / u ^ 3 := by
  have hx0 : 0 < x := hu.trans_le hx
  have hy0 : 0 < y := (half_pos hu).trans_le hy
  have e : 1 / x ^ 2 - 1 / y ^ 2 = -((x - y) * (1 / (x * y ^ 2) + 1 / (x ^ 2 * y))) := by
    field_simp
    ring
  have h1 : 1 / (x * y ^ 2) ≤ 1 / (u * (u / 2) ^ 2) := by gcongr
  have h2 : 1 / (x ^ 2 * y) ≤ 1 / (u ^ 2 * (u / 2)) := by gcongr
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / (x * y ^ 2) + 1 / (x ^ 2 * y))]
  calc _ ≤ L * (1 / (u * (u / 2) ^ 2) + 1 / (u ^ 2 * (u / 2))) := by gcongr
    _ = _ := by field_simp; ring


end Steklov.Realization.Analytic
