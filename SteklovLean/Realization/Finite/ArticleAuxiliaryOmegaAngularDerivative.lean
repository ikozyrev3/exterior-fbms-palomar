module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.AnnulusCoordinates

@[expose] public section

/-! The angular part of the first derivative of the article's ambient
conformal factor along the actual annulus. -/

noncomputable section
namespace SteklovLean.Realization.Finite
open Filter Topology
open scoped ContDiff


/-- The annular radius never drops below its exact physical-boundary value
after the boundary parameter. -/
theorem annulusRadius_ge_boundary_radius
    {c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) :
    c ≤ annulusRadius c t := by
  have hArtanhNonneg : 0 ≤ Real.artanh c := by
    have h := Real.artanh_le_artanh (x := 0) (y := c)
      (by norm_num) hc1 hc.le
    simpa using h
  have htNonneg : 0 ≤ t := hArtanhNonneg.trans ht
  have hcosh : Real.cosh (Real.artanh c) ≤ Real.cosh t := by
    apply Real.cosh_le_cosh.mpr
    simpa [abs_of_nonneg hArtanhNonneg, abs_of_nonneg htNonneg] using ht
  have hscale : 0 ≤ neckScale c := by
    dsimp [neckScale]
    positivity
  calc
    c = annulusRadius c (Real.artanh c) := (annulusRadius_boundary hc hc1).symm
    _ = neckScale c * Real.cosh (Real.artanh c) := by rw [annulusRadius]
    _ ≤ neckScale c * Real.cosh t := mul_le_mul_of_nonneg_left hcosh hscale
    _ = annulusRadius c t := by rw [annulusRadius]


-- The next lemmas establish all-order bounds for the actual normalized
-- conformal factor from the exact patch profile above.

end SteklovLean.Realization.Finite


