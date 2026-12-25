module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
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
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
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
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Smooth inverse on the image of the horizontal graph change. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The inverse chosen on the image agrees near each image point with its
smooth local inverse. -/
theorem smooth_inverse_of_local_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (f : E → E) (hi : InjOn f U)
    {n : WithTop ℕ∞}
    (hl : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ (e : E → E) = f ∧ ContDiffAt ℝ n e.symm (f x)) :
    ∀ x ∈ U, ContDiffAt ℝ n (invFunOn f U) (f x) := by
  intro x hx
  obtain ⟨e, he, heq, hs⟩ := hl x hx
  have ht : f x ∈ e.target := by
    rw [← heq]
    exact e.map_source he
  have hc : ContinuousAt (e.symm : E → E) (f x) := e.continuousAt_symm ht
  have hval : e.symm (f x) = x := by rw [← heq]; exact e.left_inv he
  have hnear : ∀ᶠ y in 𝓝 (f x), e.symm y ∈ U := by
    have hm : U ∈ 𝓝 (e.symm (f x)) := by rw [hval]; exact hU.mem_nhds hx
    exact hc hm
  have htnear : ∀ᶠ y in 𝓝 (f x), y ∈ e.target := e.open_target.mem_nhds ht
  have hevent : invFunOn f U =ᶠ[𝓝 (f x)] (e.symm : E → E) := by
    filter_upwards [hnear, htnear] with y hyU hy
    have hyf : f (e.symm y) = y := by rw [← heq]; exact e.right_inv hy
    have hh : invFunOn f U (f (e.symm y)) = e.symm y := hi.leftInvOn_invFunOn hyU
    rwa [hyf] at hh
  exact hs.congr_of_eventuallyEq hevent


end SteklovLean.Realization.Finite


