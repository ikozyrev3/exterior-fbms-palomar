module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.Holder.CircleMeanZeroCarriers
public import SteklovLean.Realization.Analytic.NeckPoissonRestriction

@[expose] public section

/-! Actual circle trace averages and zero-mean projections for the reference
transmission system. The article's `av` and `(·)₀` are constructed from the
genuine `C^{2,α}` and `C^{1,α}` trace carriers (pinned source lines 1697--1705).
-/
noncomputable section
open scoped NNReal

namespace Steklov.Realization.Analytic.Holder

local instance localInstance_cfd09093_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
open Neck

/-- The zeroth mode has mean one in the actual normalized Haar measure. -/
theorem circleC2MeanCLM_zeroMode {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    circleC2MeanCLM α (circleC2ModeJet hα1 0 false) = 1 := by
  rw [circleC2MeanCLM_apply]
  have hmode : circleC2ModeValue 0 false = 1 := by
    ext θ
    change realAngularMode (2 * Real.pi) false (0 : ℤ) θ = 1
    simp only [realAngularMode, Bool.false_eq_true, ite_false,
      circleCosine, fourier_zero, Complex.one_re]
  change circleMean (2 * Real.pi) (circleC2ModeValue 0 false) = 1
  rw [hmode, circleMean]
  simp

/-- The zero-mean part of actual `C^{2,α}` trace data, formed by subtracting
its mean times the genuine constant mode jet. -/
def circleC2MeanZeroPart {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) : CircleMeanZeroC2Jet α := by
  refine ⟨f - circleC2MeanCLM α f • circleC2ModeJet hα1 0 false, ?_⟩
  change circleC2MeanCLM α
      (f - circleC2MeanCLM α f • circleC2ModeJet hα1 0 false) = 0
  rw [map_sub, map_smul, circleC2MeanCLM_zeroMode]
  ring

/-- Mean subtraction is bounded on the complete `C^{2,α}` trace carrier. -/
theorem norm_circleC2MeanZeroPart_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) : ‖circleC2MeanZeroPart hα1 f‖ ≤ 2 * ‖f‖ := by
  have hmean : ‖circleC2MeanCLM α f‖ ≤ ‖f‖ := norm_circleC2MeanCLM_apply_le α f
  have hmode : ‖circleC2ModeJet hα1 0 false‖ ≤ 1 := norm_circleC2ModeJet_zero_le hα1
  have hconst : ‖circleC2MeanCLM α f • circleC2ModeJet hα1 0 false‖ ≤ ‖f‖ := by
    rw [norm_smul]
    calc
      ‖circleC2MeanCLM α f‖ * ‖circleC2ModeJet hα1 0 false‖ ≤ ‖f‖ * 1 :=
        mul_le_mul hmean hmode (norm_nonneg _) (norm_nonneg _)
      _ = ‖f‖ := by ring
  change ‖f - circleC2MeanCLM α f • circleC2ModeJet hα1 0 false‖ ≤ 2 * ‖f‖
  calc
    ‖f - circleC2MeanCLM α f • circleC2ModeJet hα1 0 false‖ ≤
        ‖f‖ + ‖circleC2MeanCLM α f • circleC2ModeJet hα1 0 false‖ := norm_sub_le _ _
    _ ≤ 2 * ‖f‖ := by
      calc
        _ ≤ ‖f‖ + ‖f‖ := add_le_add le_rfl hconst
        _ = 2 * ‖f‖ := by ring


end Steklov.Realization.Analytic.Holder

namespace Steklov.Realization.Analytic

open Filter Neck Holder

variable {E : Type*} [Fintype E] [DecidableEq E]


end Steklov.Realization.Analytic
