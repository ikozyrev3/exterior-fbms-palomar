module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticleFullBridgeRadialProjection

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- With q = a/r, y = a cosh σ/r and signed d = ±ak cos(2φ)/4,
the corrected horizontal radius divided by r is this expression. -/
def radial (z : (ℝ × ℝ) × ℝ) : ℝ :=
  z.2 - z.1.2 * z.1.1^2 * Real.sqrt (z.2^2-z.1.1^2) / z.2^2


/-- Exact dimensional restoration on the positive tail. -/
theorem radial_restore {a k r y : ℝ} (φ : Real.Angle) (ha : 0 < a) (hr : 0 < r)
    (hy : a/r < y) :
    articleFullBridgeRadialCoefficient a k (Real.arcosh (y*r/a)) φ =
      r * radial ((a/r,a*k*Real.Angle.cos (2 • φ)/4),y) := by
  have hp : 0 < y := lt_trans (by positivity) hy
  have hu : 1 < y*r/a := (lt_div_iff₀ ha).mpr (by
    rw [one_mul]; exact (div_lt_iff₀ hr).mp hy)
  have hs : Real.sqrt ((y*r/a)^2-1) = r/a * Real.sqrt (y^2-(a/r)^2) := by
    rw [show (y*r/a)^2-1 = (r/a)^2 * (y^2-(a/r)^2) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold articleFullBridgeRadialCoefficient radial
  dsimp only
  rw [Real.tanh_arcosh hu.le,Real.cosh_arcosh hu.le,hs]
  field_simp

theorem radial_reflect (a k σ : ℝ) (φ : Real.Angle) :
    articleFullBridgeRadialCoefficient a k (-σ) φ =
      articleFullBridgeRadialCoefficient a (-k) σ φ := by
  simp [articleFullBridgeRadialCoefficient, Real.tanh_eq_sinh_div_cosh, neg_div]


end SteklovLean.Realization.Finite.BridgeScale


