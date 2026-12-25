module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckJointFirstParticular

@[expose] public section

/-! Package the half-neck particular solution and its source coefficient as a
bounded linear map of the actual half-neck source and prescribed waist gauge.
The carrier is the reference half-catenoid cylinder; no preglued geometry is
implicit in this operator. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

/-- The full-neck first-mode source coefficient is a bounded functional on the
actual complete angular Hölder source carrier. -/
def jointFirstSourceCoefficientCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 0 < S) (α : ℝ≥0) (sine : Bool) :
    AngularSource S α →L[ℝ] ℝ :=
  (firstCoefficientCLM χ hS.le α).comp
    ((2 : ℝ) • neckAngularMomentSourceCLM S α sine 1)

@[simp] theorem jointFirstSourceCoefficientCLM_apply
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : AngularSource S α) (sine : Bool) :
    jointFirstSourceCoefficientCLM χ hS α sine q =
      jointFirstSourceCoefficient χ hS q sine := rfl


end Steklov.Realization.Analytic.Neck

open Steklov.Realization.Analytic.Neck


