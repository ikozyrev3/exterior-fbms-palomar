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
public import SteklovLean.RiemannianLeviCivita

@[expose] public section

/-! Local transport of Levi-Civita differentiation between different manifolds.
The hypotheses concern only a smooth map, its invertible differential, metric
pullback and germs of related vector fields; no connection equality is assumed. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold VectorField Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.RiemannianLocalIsometryConnection

section Koszul
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- Full Koszul identity, without a commuting-frame restriction. -/
theorem koszul (X Y Z : ∀ q : M, TangentSpace I q) (p : M)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p)
    (hZ : MDiffAt (T% Z) p) :
    2 * inner ℝ (RiemannianLeviCivita.connection I Y p (X p)) (Z p) =
      mvfderiv I (fun q => inner ℝ (Y q) (Z q)) p (X p) +
      mvfderiv I (fun q => inner ℝ (X q) (Z q)) p (Y p) -
      mvfderiv I (fun q => inner ℝ (X q) (Y q)) p (Z p) +
      inner ℝ (mlieBracket I X Y p) (Z p) -
      inner ℝ (mlieBracket I Y Z p) (X p) -
      inner ℝ (mlieBracket I X Z p) (Y p) := by
  let cov := RiemannianLeviCivita.connection (M := M) I
  have h1 := (TangentContorsion.tangentMetricCompatible_iff cov).mp
    (RiemannianLeviCivita.connection_metric I) hX hY hZ
  have h2 := (TangentContorsion.tangentMetricCompatible_iff cov).mp
    (RiemannianLeviCivita.connection_metric I) hY hX hZ
  have h3 := (TangentContorsion.tangentMetricCompatible_iff cov).mp
    (RiemannianLeviCivita.connection_metric I) hZ hX hY
  have hxy := congrArg (fun v => inner ℝ v (Z p))
    ((cov.torsion_eq_zero_iff.mp (RiemannianLeviCivita.connection_torsion_eq_zero I)) hX hY)
  have hyz := congrArg (fun v => inner ℝ v (X p))
    ((cov.torsion_eq_zero_iff.mp (RiemannianLeviCivita.connection_torsion_eq_zero I)) hY hZ)
  have hxz := congrArg (fun v => inner ℝ v (Y p))
    ((cov.torsion_eq_zero_iff.mp (RiemannianLeviCivita.connection_torsion_eq_zero I)) hX hZ)
  simp only [inner_sub_left] at hxy hyz hxz
  change 2 * inner ℝ (cov Y p (X p)) (Z p) = _
  simp only [real_inner_comm] at h1 h2 h3 hxy hyz hxz ⊢
  linarith
end Koszul

section Related
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H] [TopologicalSpace M]
  [TopologicalSpace H'] [TopologicalSpace N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  [ChartedSpace H M] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]


end Related
section Metric
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [TopologicalSpace H'] [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N] [T2Space N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  [ChartedSpace H M] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle E' (TangentSpace J : N → Type _)]
  [IsContMDiffRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  [IsContMDiffRiemannianBundle J 2 E' (TangentSpace J : N → Type _)]


end Metric
end SteklovLean.RiemannianLocalIsometryConnection


