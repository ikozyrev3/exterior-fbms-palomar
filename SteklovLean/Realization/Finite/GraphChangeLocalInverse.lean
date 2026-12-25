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

/-! Local inverse charts for small horizontal displacements. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- A smooth horizontal displacement whose increments have norm below the
identity's yields a genuine local inverse chart of the shifted coordinates. -/
theorem exists_local_chart_of_small_displacement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d : E → E) (U : Set E) (hU : IsOpen U) (x : E) (hx : x ∈ U)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hd : ContDiffAt ℝ n d x)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hLip : ∀ y ∈ U, ∀ z ∈ U, ‖d y - d z‖ ≤ q * ‖y-z‖) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
      (e : E → E) = (fun y => y + d y) ∧ ContDiffAt ℝ n e.symm (x + d x) := by
  let L : NNReal := ⟨q,hq⟩
  have hl : LipschitzOnWith L d U := LipschitzOnWith.of_dist_le_mul (by
    intro y hy z hz
    change dist (d y) (d z) ≤ q * dist y z
    simpa only [dist_eq_norm] using hLip y hy z hz)
  have hnorm : ‖fderiv ℝ d x‖ ≤ q :=
    norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) hl
  have hu : IsUnit (ContinuousLinearMap.id ℝ E + fderiv ℝ d x) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -(fderiv ℝ d x))
      (by simpa only [norm_neg] using hnorm.trans_lt hq1)
    simpa only [sub_neg_eq_add, ContinuousLinearMap.one_def] using h
  let e' := ContinuousLinearEquiv.ofUnit hu.unit
  have he' : (e' : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ d x :=
    hu.unit_spec
  have hf : HasFDerivAt (fun y : E => y + d y) (e' : E →L[ℝ] E) x := by
    rw [he']
    exact (hasFDerivAt_id x).add (hd.differentiableAt (by exact hn)).hasFDerivAt
  have hc : ContDiffAt ℝ n (fun y : E => y + d y) x := contDiffAt_id.add hd
  let e := hc.toOpenPartialHomeomorph (fun y : E => y + d y) hf hn
  refine ⟨e, hc.mem_toOpenPartialHomeomorph_source hf hn, rfl, ?_⟩
  exact hc.to_localInverse hf hn


end SteklovLean.Realization.Finite


