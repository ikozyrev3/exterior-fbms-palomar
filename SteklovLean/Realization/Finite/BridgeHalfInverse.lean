module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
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
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticleBridgeDefinitions

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1200000

abbrev Params := ℝ × ℝ × ℝ × ℝ

/-- q = a/r, y = a cosh σ/r, the other inputs are aA, aE and
ak cos(2φ)/4. The opposite tail changes the sign of the last input. -/
def halfRadial (z : Params × ℝ) : ℝ :=
  let q := z.1.1
  let y := z.2
  y - q * (z.1.2.1 + z.1.2.2.1 * q^2 / y^2 +
    z.1.2.2.2 * q * Real.sqrt (y^2-q^2) / y^2)


def inputs (a k q φ : ℝ) : Params :=
  (q,a * articleBridgeHalfA φ,a * articleBridgeHalfE φ,a*k/4 * Real.cos (2*φ))

theorem half_restore {a k r y : ℝ} (φ : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hy : a/r < y) :
    articleHalfBridgeRawHorizontalRadius a k (Real.arcosh (y*r/a)) φ =
      r * halfRadial (inputs a k (a/r) φ,y) := by
  have hp : 0 < y := lt_trans (by positivity) hy
  have hu : 1 < y*r/a := (lt_div_iff₀ ha).mpr (by
    rw [one_mul]; exact (div_lt_iff₀ hr).mp hy)
  have hs : Real.sqrt ((y*r/a)^2-1) = r/a * Real.sqrt (y^2-(a/r)^2) := by
    rw [show (y*r/a)^2-1 = (r/a)^2 * (y^2-(a/r)^2) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold articleHalfBridgeRawHorizontalRadius articleBridgeSphereCorrection halfRadial inputs
  dsimp only
  rw [Real.tanh_arcosh hu.le,Real.cosh_arcosh hu.le,hs]
  field_simp


end SteklovLean.Realization.Finite.BridgeScale


