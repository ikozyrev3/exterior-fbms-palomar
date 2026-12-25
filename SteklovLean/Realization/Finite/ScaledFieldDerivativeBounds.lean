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
public import SteklovLean.Realization.Finite.ScaledHolderProductBound

@[expose] public section

/-! Derivative bounds extracted from the original scaled field norm. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The original finite scaled norm bounds the pointwise derivative on an
open chart by the inverse physical radius. -/
theorem scaled_field_fderiv_bound
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {u : E → F} {k : ℕ} {a r ε : ℝ}
    (hu : ScaledHolder.MemScaledHolder s (k+1) a r u)
    (hε : ScaledHolder.scaledHolderNorm s (k+1) a r u ≤ ε) :
    ∀ x ∈ s, ‖fderiv ℝ u x‖ ≤ ε / r := by
  have hd := hu.fderivWithin hs.uniqueDiffOn
  have hnorm := (hu.scaled_derivative_le hs.uniqueDiffOn).trans hε
  intro x hx
  have hb := (ScaledHolder.ofReal_norm_le_eSupNormOn s (fderivWithin ℝ u s) x hx).trans
    (ScaledHolder.eSupNormOn_le_eScaledHolderNorm s k a r (fderivWithin ℝ u s))
  have hh := ENNReal.toReal_mono hd.2.2.2.2.ne hb
  have hh' : ‖fderiv ℝ u x‖ ≤ ScaledHolder.scaledHolderNorm s k a r (fderivWithin ℝ u s) := by
    simpa only [fderivWithin_of_isOpen hs hx, ENNReal.toReal_ofReal (norm_nonneg _),
      ScaledHolder.scaledHolderNorm] using hh
  apply (le_div_iff₀ hu.2.2.1).mpr
  calc
    ‖fderiv ℝ u x‖ * r ≤ ScaledHolder.scaledHolderNorm s k a r (fderivWithin ℝ u s) * r :=
      mul_le_mul_of_nonneg_right hh' hu.2.2.1.le
    _ ≤ ε := by simpa only [mul_comm] using hnorm


/-- On an open carrier the second derivative is controlled by the square of
the inverse radius, using the actual iterated derivative of the field. -/
theorem scaled_field_second_fderiv_bound
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {u : E → F} {k : ℕ} {a r ε : ℝ}
    (hu : ScaledHolder.MemScaledHolder s (k+2) a r u)
    (hε : ScaledHolder.scaledHolderNorm s (k+2) a r u ≤ ε) :
    ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε / r^2 := by
  have hd := hu.fderivWithin hs.uniqueDiffOn
  have hn := (hu.scaled_derivative_le hs.uniqueDiffOn).trans hε
  have hdn : ScaledHolder.scaledHolderNorm s (k+1) a r (fderivWithin ℝ u s) ≤ ε / r :=
    (le_div_iff₀ hu.2.2.1).mpr (by simpa only [mul_comm] using hn)
  have hdd := scaled_field_fderiv_bound hs hd hdn
  intro x hx
  have he : fderivWithin ℝ u s =ᶠ[𝓝 x] fderiv ℝ u :=
    (hs.eventually_mem hx).mono (fun y hy => fderivWithin_of_isOpen hs hy)
  have hh := hdd x hx
  rw [he.fderiv_eq] at hh
  simpa only [div_div, pow_two] using hh


/-- On a convex open chart the actual first derivative has the Lipschitz
constant given by the scaled second-derivative bound. -/
theorem scaled_field_fderiv_increment
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) (hsc : Convex ℝ s)
    {u : E → F} {k : ℕ} {a r ε : ℝ}
    (hu : ScaledHolder.MemScaledHolder s (k+2) a r u)
    (hε : ScaledHolder.scaledHolderNorm s (k+2) a r u ≤ ε) :
    ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ (ε / r^2) * ‖x-y‖ := by
  have hd := hu.2.2.2.1.fderiv_of_isOpen hs
    (show (1 : WithTop ℕ∞) + 1 ≤ ((k+2 : ℕ) : WithTop ℕ∞) by exact_mod_cast Nat.le_add_left 2 k)
  have hb := scaled_field_second_fderiv_bound hs hu hε
  intro x hx y hy
  exact hsc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd.differentiableOn (by norm_num) z hz).differentiableAt (hs.mem_nhds hz))
    hb hy hx

end SteklovLean.Realization.Finite


