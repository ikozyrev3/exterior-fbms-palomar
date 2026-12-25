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

/-! Affine subtraction for smooth native remainders. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite

/-- Remove the true first jet at an arbitrary native centre. -/
def affineRemainderAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (z x : E) : F :=
  f x - (f z + fderiv ℝ f z (x-z))

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affineRemainderAt_hasFDerivAt (f : E → F) (z : E) {x : E}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (affineRemainderAt f z) (fderiv ℝ f x - fderiv ℝ f z) x := by
  have h := hf.hasFDerivAt.sub ((hasFDerivAt_const (𝕜 := ℝ) (f z) x).add
    ((fderiv ℝ f z).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)))
  change HasFDerivAt (affineRemainderAt f z) _ x at h
  simpa using h

theorem affineRemainderAt_contDiffAt (f : E → F) (z x : E)
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (affineRemainderAt f z) x := by
  exact hf.sub (contDiffAt_const.add
    ((fderiv ℝ f z).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)))

/-- The higher jets are exactly the higher jets of the original function. -/
theorem norm_iteratedFDeriv_affineRemainderAt (f : E → F) (z x : E)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+2) (affineRemainderAt f z) x‖ =
      ‖iteratedFDeriv ℝ (n+2) f x‖ := by
  have hx : ContDiffAt ℝ ∞ f x := mem_of_mem_nhds hf
  have he : fderiv ℝ (affineRemainderAt f z) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y - fderiv ℝ f z) := by
    filter_upwards [hf] with y hy
    exact (affineRemainderAt_hasFDerivAt f z (hy.differentiableAt (by simp))).fderiv
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hx.fderiv_right (by simp)
  rw [← norm_iteratedFDeriv_fderiv (n := n+1),
    (he.iteratedFDeriv ℝ (n+1)).eq_of_nhds,
    show (fun y => fderiv ℝ f y - fderiv ℝ f z) =
      (fderiv ℝ f - fun _ => fderiv ℝ f z) from rfl,
    iteratedFDeriv_sub_apply (hd.of_le (by simp)) contDiffAt_const]
  have hz : iteratedFDeriv ℝ (n+1) (fun _ : E => fderiv ℝ f z) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (by omega : n+1 ≠ 0)]
    rfl
  rw [hz, sub_zero, norm_iteratedFDeriv_fderiv]


end
end SteklovLean.Realization.Finite


