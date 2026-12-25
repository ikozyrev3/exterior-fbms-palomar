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
public import SteklovLean.Realization.Finite.ScaledHolderComposition

@[expose] public section

/-! Highest-jet increments from the original scaled norm. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.Realization.Finite

/-- The highest actual jet has the Hölder bound with the exact physical
scale factor. No extension outside the original open set is required. -/
theorem scaled_field_top_jet_increment
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set E} (ho : IsOpen T) {u : E → F} {k : ℕ} {a r ε : ℝ}
    (hu : ScaledHolder.MemScaledHolder T k a r u)
    (hn : ScaledHolder.scaledHolderNorm T k a r u ≤ ε)
    {x y : E} (hx : x ∈ T) (hy : y ∈ T) :
    ‖iteratedFDeriv ℝ k u x - iteratedFDeriv ℝ k u y‖ ≤
      (ε / r^((k : ℝ)+a)) * ‖x-y‖^a := by
  have hr := hu.2.2.1
  have hp : 0 < r^((k : ℝ)+a) := Real.rpow_pos_of_pos hr _
  let H := ScaledHolder.eHolderSeminormOn T a (iteratedFDerivWithin ℝ k u T)
  have hb : ENNReal.ofReal (r^((k : ℝ)+a)) * H ≤
      ScaledHolder.eScaledHolderNorm T k a r u := by
    exact le_add_of_nonneg_left (by positivity)
  have hh := (ENNReal.toReal_mono hu.2.2.2.2.ne hb).trans hn
  have hh' : H.toReal ≤ ε / r^((k : ℝ)+a) := by
    apply (le_div_iff₀ hp).2
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, mul_comm,
      ScaledHolder.scaledHolderNorm] using hh
  have hfinite : H < ⊤ := hu.top_holder_lt_top
  have h := ScaledHolder.norm_sub_le_holderSeminorm T a
    (iteratedFDerivWithin ℝ k u T) hfinite hx hy
  rw [iteratedFDerivWithin_of_isOpen k ho hx,
    iteratedFDerivWithin_of_isOpen k ho hy, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg (norm_nonneg _) _))

end SteklovLean.Realization.Finite


