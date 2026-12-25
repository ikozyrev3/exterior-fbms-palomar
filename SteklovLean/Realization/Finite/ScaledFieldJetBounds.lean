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
public import SteklovLean.Realization.Finite.ScaledHolderConvex

@[expose] public section

/-! Pointwise bounds for every actual jet of the original scaled field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace SteklovLean.Realization.Finite

/-- Each derivative up to the given order is bounded by its original
scaled norm, with the exact inverse power of the physical radius. -/
theorem scaled_field_iteratedFDeriv_bound
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set E} (ho : IsOpen T) {u : E → F} {k j : ℕ} {a r ε : ℝ}
    (hu : ScaledHolder.MemScaledHolder T k a r u)
    (hn : ScaledHolder.scaledHolderNorm T k a r u ≤ ε) (hj : j ≤ k)
    (x : E) (hx : x ∈ T) :
    ‖iteratedFDeriv ℝ j u x‖ ≤ ε / r^j := by
  have hr := hu.2.2.1
  have hp : 0 < r^j := pow_pos hr _
  have h := (ScaledHolder.ofReal_norm_le_eSupNormOn T
    (iteratedFDerivWithin ℝ j u T) x hx)
  have hw := ScaledHolder.weighted_jet_sup_le_eScaledHolderNorm T k j a r u hj
  have hh := (mul_le_mul' (le_refl (ENNReal.ofReal (r^j))) h).trans (hw.trans le_rfl)
  have h' := ENNReal.toReal_mono hu.2.2.2.2.ne hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (norm_nonneg _)] at h'
  have he : iteratedFDerivWithin ℝ j u T x = iteratedFDeriv ℝ j u x :=
    iteratedFDerivWithin_of_isOpen j ho hx
  rw [he] at h'
  change r^j * ‖iteratedFDeriv ℝ j u x‖ ≤ ScaledHolder.scaledHolderNorm T k a r u at h'
  apply (le_div_iff₀ hp).2
  exact (by simpa only [mul_comm] using h' : ‖iteratedFDeriv ℝ j u x‖ * r^j ≤
    ScaledHolder.scaledHolderNorm T k a r u) |>.trans hn


end SteklovLean.Realization.Finite


