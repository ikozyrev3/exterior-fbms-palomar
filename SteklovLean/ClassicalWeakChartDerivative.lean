module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.ChartDerivComp
public import SteklovLean.ClosableManifold

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.SecondOrderPre
end SteklovLean.SecondOrderPre
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

/-! # Local classical witnesses for the original weak chart derivatives
C1 regularity is required only on an open part of the original manifold.
The classical derivative supplies an independent local weak witness there;
scalar almost-everywhere equality then determines the weak derivative by
distributional uniqueness. No global smooth representative is presumed.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ClassicalWeakChartDerivative
open ClosableManifold WeakDeriv SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The honest interior chart restricted to the specified original open set. -/
def modelDomain (c : M) (S : Set M) : Set E :=
  chartU I c ∩ (extChartAt I c).symm ⁻¹' S

theorem isOpen_modelDomain (c : M) {S : Set M} (hS : IsOpen S) :
    IsOpen (modelDomain I c S) :=
  ((continuousOn_extChartAt_symm c).mono (chartU_subset_target I c)).isOpen_inter_preimage
    (isOpen_chartU I c) hS


/-- The actual chart derivative reads the actual manifold differential;
the scalar function may be C1 only on the specified open set. -/
theorem fderiv_chartRep_reading (c : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) {y : E} (hy : y ∈ modelDomain I c S) (v : E) :
    fderiv ℝ (chartRep I c f) y v =
      mvfderiv I f ((extChartAt I c).symm y)
        (SteklovLean.chartFrame I c ((extChartAt I c).symm y) v) := by
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    have ht := (extChartAt I c).map_target (chartU_subset_target I c hy.1)
    rwa [extChartAt_source] at ht
  have hright := (extChartAt I c).right_inv (chartU_subset_target I c hy.1)
  have hF := ((hf _ hy.2).contMDiffAt (hS.mem_nhds hy.2)).mdifferentiableAt (by norm_num)
  rw [fderiv_chartRep I c f hy.1,
    ← fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I hy.1)]
  simpa only [hright] using ChartDerivComp.fderivWithin_comp_chart_apply I hp hF v

variable (μ : Measure E) [μ.IsAddHaarMeasure]


end SteklovLean.ClassicalWeakChartDerivative


