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
public import Mathlib.Analysis.InnerProductSpace.Trace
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
public import SteklovLean.ImmersionLeviCivita

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionSmoothLeviRegularity
end SteklovLean.ImmersionSmoothLeviRegularity
namespace SteklovLean.RegularEndOriginalNativeCurvature
end SteklovLean.RegularEndOriginalNativeCurvature

@[expose] public section

/-!
# Regularity of native curvature on the original smooth surface

The Riemann commutator uses two successive derivatives of the original
immersion-induced Levi--Civita connection.  Smoothness of the immersion and
the preceding C¹ action theorem make this a continuous tangent field on
globally C² test fields, including across the compact core.
-/

noncomputable section
open Bundle Manifold VectorField
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionGlobalNativeCurvatureRegularity

open ImmersionCoordinates ImmersionLeviCivita
open ImmersionSmoothLeviRegularity RegularEndOriginalNativeCurvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- Generic-source version of the original-end native Riemann commutator,
with exactly the same sign convention. -/
def globalNativeRiemann (F : C2Immersion (M := M) I)
    (X Y Z : ∀ p : M, TangentSpace I p) (p : M) : TangentSpace I p :=
  inducedLeviConnection F
      (fun q => inducedLeviConnection F Z q (Y q)) p (X p) -
    inducedLeviConnection F
      (fun q => inducedLeviConnection F Z q (X q)) p (Y p) -
    inducedLeviConnection F Z p (VectorField.mlieBracket I X Y p)


abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H₀ M₀ : Type*} [TopologicalSpace H₀] [TopologicalSpace M₀]
  [MeasurableSpace M₀] [BorelSpace M₀] [SecondCountableTopology M₀]
  [T2Space M₀]
  {I₀ : ModelWithCorners ℝ GraphBase H₀} [ChartedSpace H₀ M₀]
  [IsManifold I₀ ∞ M₀]


end SteklovLean.ImmersionGlobalNativeCurvatureRegularity


