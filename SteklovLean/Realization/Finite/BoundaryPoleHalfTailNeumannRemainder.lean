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
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticleBridgeTailCorrection
public import SteklovLean.Realization.Finite.ArticleHalfCorrectionBoundary

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite
open ArticleHalfCorrectionBoundary

/-- The concrete continuation of the article half-tail to the whole
native closed half-plane. -/
def boundaryPoleNativeHalfTail (c : ℝ) (w : ℝ × ℝ) : ℝ :=
  edgeCorrection c (if 0 < w.2 then 1 else -1) w.1 w.2

/-- Its interior values are exactly the literal polar half-tail, including
the central normal ray. -/
theorem boundaryPoleNativeHalfTail_eq_article (c : ℝ) (w : ℝ × ℝ) (hw : 0 < w.1) :
    boundaryPoleNativeHalfTail c w = articleBridgeHalfTailCorrection c
      (Real.sqrt (w.1^2+w.2^2)) (Real.arctan (w.2/w.1)) := by
  by_cases hy : w.2 = 0
  · have hc := ArticleGapExpansionCore.angularCorrection_eq_cartesian_polar c w.1 w.2 hw
    change boundaryPoleNativeHalfTail c w = ArticleGapExpansionCore.angularCorrection c
      (Real.sqrt (w.1^2+w.2^2)) (Real.arctan (w.2/w.1))
    rw [hc]
    simp [boundaryPoleNativeHalfTail,edgeCorrection,ArticleGapExpansionCore.correction,hy]
  · rw [boundaryPoleNativeHalfTail,← correction_eq_edgeCorrection c w.1 w.2 hw hy,
      ← ArticleGapExpansionCore.angularCorrection_eq_cartesian_polar c w.1 w.2 hw]
    rfl


end SteklovLean.Realization.Finite


