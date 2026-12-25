module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import SteklovLean.Realization.Finite.RadialJacobi

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite


/-- Literal parameter c(d) in the source critical-limit lemma. -/
def realizationCriticalParameter (d : ℝ) : ℝ := Real.sqrt ((1 - d) / 2)

/-- The source parameter really has criticality d, rather than a new
unrelated variable being used for the limit. -/
theorem realizationCriticalParameter_criticality {d : ℝ} (hd : d ≤ 1) :
    criticality (realizationCriticalParameter d) = d := by
  unfold criticality realizationCriticalParameter
  rw [Real.sq_sqrt (by linarith : 0 ≤ (1 - d) / 2)]
  ring

/-- The original critical approach stays in the actual annulus parameter
range, so subsequent geometric fields use their original carriers. -/
theorem realizationCriticalParameter_mem_Ioo {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < realizationCriticalParameter d := by
    unfold realizationCriticalParameter
    exact Real.sqrt_pos.mpr (by linarith [hd.2])
  have hs : realizationCriticalParameter d ^ 2 = (1 - d) / 2 := by
    unfold realizationCriticalParameter
    exact Real.sq_sqrt (by linarith [hd.2])
  exact ⟨hp, by nlinarith [hd.1]⟩

theorem realizationCriticalParameter_zero_indices :
    realizationCriticalParameter 0 - Real.sqrt (1 - realizationCriticalParameter 0 ^ 2) = 0 ∧
    realizationCriticalParameter 0 + Real.sqrt (1 - realizationCriticalParameter 0 ^ 2) = Real.sqrt 2 := by
  have hs : realizationCriticalParameter 0 ^ 2 = (1 / 2 : ℝ) := by
    unfold realizationCriticalParameter
    norm_num [Real.sq_sqrt]
  have hn : 0 ≤ realizationCriticalParameter 0 := Real.sqrt_nonneg _
  have he : Real.sqrt (1 - realizationCriticalParameter 0 ^ 2) = realizationCriticalParameter 0 := by
    rw [hs]
    unfold realizationCriticalParameter
    norm_num
  rw [he]
  refine ⟨sub_self _, ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]


end SteklovLean.Realization.Finite


