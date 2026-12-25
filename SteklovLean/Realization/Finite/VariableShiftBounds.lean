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

/-! Two-point bounds for a field evaluated at a variable displacement. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.Realization.Finite


/-- Quadratic Taylor remainder for the actual field on a convex domain. -/
theorem convex_taylor_remainder_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set E} (hT : Convex ℝ T) (f : E → F)
    (hf : ∀ z ∈ T, DifferentiableAt ℝ f z) {H : ℝ} (hH : 0 ≤ H)
    (hd : ∀ z ∈ T, ∀ w ∈ T, ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ H * ‖z-w‖)
    {x y : E} (hx : x ∈ T) (hy : y ∈ T) :
    ‖f y - f x - (fderiv ℝ f x) (y-x)‖ ≤ H * ‖y-x‖^2 := by
  let S := T ∩ Metric.closedBall x ‖y-x‖
  have hxs : x ∈ S := ⟨hx, by simp⟩
  have hys : y ∈ S := ⟨hy, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  let g := fun z => f z - f x - (fderiv ℝ f x) (z-x)
  have hg (z : E) (hz : z ∈ S) : HasFDerivAt g
      (fderiv ℝ f z - fderiv ℝ f x) z := by
    have hi := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)
    have hh := (fderiv ℝ f x).hasFDerivAt.comp z hi
    have hh' : HasFDerivAt (fun w => (fderiv ℝ f x) (w-x))
        (fderiv ℝ f x) z := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using hh
    exact ((hf z hz.1).hasFDerivAt.sub_const (f x)).sub hh'
  have hb (z : E) (hz : z ∈ S) : ‖fderiv ℝ g z‖ ≤ H * ‖y-x‖ := by
    rw [(hg z hz).fderiv]
    apply (hd z hz.1 x hx).trans
    apply mul_le_mul_of_nonneg_left _ hH
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.2
  have h := (hT.inter (convex_closedBall x ‖y-x‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg z hz).differentiableAt) hb hxs hys
  simpa only [g, sub_self, map_zero, sub_zero, pow_two, mul_assoc] using h


end SteklovLean.Realization.Finite


