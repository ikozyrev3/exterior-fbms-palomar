module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.HoleExteriorPoisson

@[expose] public section

/-! Actual mixed physical radial/angular derivatives of the exterior seed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set Neck
local instance localInstance_f5d03f0c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeExteriorPoissonSource_c1_derivative {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (g : CircleC1Jet α) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => values (holeExteriorPoissonSource hR hr g.val.1)
      (φ : AddCircle (2*Real.pi)))
      (values (holeExteriorPoissonSource hR hr g.val.2) (θ : AddCircle (2*Real.pi))) θ := by
  have h := hasDerivAt_circlePoissonFamily (sourceToContinuousCLM α g.val.1)
    (sourceToContinuousCLM α g.val.2) (circleC1Jet_hasDerivAt g) (R/r) θ
  have hv (q : Source (AddCircle (2*Real.pi)) α) (φ : AddCircle (2*Real.pi)) :
      circlePoissonFamily (R/r) (sourceToContinuousCLM α q) φ=
        values (holeExteriorPoissonSource hR hr q) φ :=
    holeExteriorPoissonContinuous_source_values hR q ⟨r,hr⟩ φ
  simpa only [hv] using! h


end Steklov.Realization.Analytic
