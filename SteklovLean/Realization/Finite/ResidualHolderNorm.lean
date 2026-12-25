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
public import SteklovLean.Realization.Finite.ScaledHolderProducts

@[expose] public section

/-! Original scaled Hölder norm of the graph residual. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped NNReal
namespace SteklovLean.Realization.Finite
open ScaledHolder

/-- Convert actual value and increment estimates into the original
order-zero scaled norm. -/
theorem memScaledHolder_zero_of_bounds
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (u : E → F) {a r M H : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hc : ContinuousOn u S) (hm : ∀ x ∈ S, ‖u x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ H * ‖x-y‖^a) :
    MemScaledHolder S 0 a r u ∧ scaledHolderNorm S 0 a r u ≤ M + r^a*H := by
  have hs : eSupNormOn S u ≤ ENNReal.ofReal M := by
    apply iSup_le
    intro x
    exact ENNReal.ofReal_le_ofReal (hm x x.property)
  have ht : eHolderSeminormOn S a u ≤ ENNReal.ofReal H := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    by_cases he : (x : E) = y
    · have : x = y := Subtype.ext he
      subst y
      simp
    · apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr he) a)).mpr
      simpa only [dist_eq_norm] using hh x x.property y y.property
  have hs' : eSupNormOn S u < ⊤ := hs.trans_lt ENNReal.ofReal_lt_top
  have ht' : eHolderSeminormOn S a u < ⊤ := ht.trans_lt ENNReal.ofReal_lt_top
  have he : eScaledHolderNorm S 0 a r u =
      eSupNormOn S u + ENNReal.ofReal (r^a) * eHolderSeminormOn S a u :=
    eScaledHolderNorm_zero_order S a r u
  have hmem : MemScaledHolder S 0 a r u := by
    refine ⟨ha, ha1, hr, contDiffOn_zero.mpr hc, ?_⟩
    rw [he]
    exact ENNReal.add_lt_top.mpr ⟨hs', ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht'⟩
  refine ⟨hmem, ?_⟩
  unfold scaledHolderNorm
  rw [he, ENNReal.toReal_add hs'.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht'.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  have hs'' : (eSupNormOn S u).toReal ≤ M := by
    simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  have ht'' : (eHolderSeminormOn S a u).toReal ≤ H := by
    simpa only [ENNReal.toReal_ofReal hH] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  exact add_le_add hs'' (mul_le_mul_of_nonneg_left ht'' (Real.rpow_nonneg hr.le _))


end SteklovLean.Realization.Finite


