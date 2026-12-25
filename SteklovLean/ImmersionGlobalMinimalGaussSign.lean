module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.MetricSpace.Contracting
public import SteklovLean.ImmersionMinimalCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionSecondFundamentalFormSymmetry
end SteklovLean.ImmersionSecondFundamentalFormSymmetry
namespace SteklovLean.MinimalCoordinateTraceBasisIndependent
end SteklovLean.MinimalCoordinateTraceBasisIndependent
namespace SteklovLean.RegularEndExtrinsicGaussBound
end SteklovLean.RegularEndExtrinsicGaussBound

@[expose] public section

/-!
# Pointwise Gauss sign of a minimal immersion on the whole surface

The intrinsic Gauss identification has currently been proved on original
regular graph ends.  This file establishes the corresponding algebraic sign
for the genuine second fundamental form at every source point, including the
compact core.  It does not claim continuity or frame independence of the
globally selected scalar.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ImmersionGlobalMinimalGaussSign

open ImmersionCoordinates ImmersionPullbackMetric
open ImmersionMinimalCoordinates ImmersionPointwiseSecondFundamentalForm
open ImmersionSecondFundamentalFormSymmetry
open RegularEndExtrinsicGaussBound MinimalCoordinateTrace
open MinimalCoordinateTraceBasisIndependent

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The genuine second-fundamental-form Gauss contraction in the pointwise
orthonormal tangent basis used by the actual immersion-minimality package. -/
def canonicalExtrinsicGaussScalar
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2) (p : M) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  let II := ambientPointwiseSecondFundamentalForm F p
  inner ℝ (II (b 0) (b 0)) (II (b 1) (b 1)) -
    inner ℝ (II (b 0) (b 1)) (II (b 1) (b 0))


abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H₀ M₀ : Type*} [TopologicalSpace H₀] [TopologicalSpace M₀]
  [MeasurableSpace M₀] [BorelSpace M₀] [SecondCountableTopology M₀]
  [T2Space M₀]
  {I₀ : ModelWithCorners ℝ GraphBase H₀} [ChartedSpace H₀ M₀]
  [IsManifold I₀ ∞ M₀]


end SteklovLean.ImmersionGlobalMinimalGaussSign


