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

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eSupNormOn_zero (s : Set E) : eSupNormOn s (0 : E → F) = 0 := by
  simp [eSupNormOn]

theorem eHolderSeminormOn_zero (s : Set E) (a : ℝ) : eHolderSeminormOn s a (0 : E → F) = 0 := by
  simp [eHolderSeminormOn]

/-- The actual complete source quantity vanishes on zero, including its
higher TRUE within-domain jets; no derivative identity is assumed. -/
theorem eScaledHolderNorm_zero (s : Set E) (hs : UniqueDiffOn ℝ s) (k : ℕ) (a r : ℝ) :
    eScaledHolderNorm s k a r (0 : E → F) = 0 := by
  have he (j : ℕ) : EqOn (iteratedFDerivWithin ℝ j (0 : E → F) s) 0 s := by
    intro x hx
    have h := iteratedFDerivWithin_const_smul_apply (a := (0 : ℝ))
      (f := (0 : E → F)) (contDiffWithinAt_const : ContDiffWithinAt ℝ j (0 : E → F) s x) hs hx
    simpa only [zero_smul, Pi.zero_apply] using h
  have hS (j : ℕ) : eSupNormOn s (iteratedFDerivWithin ℝ j (0 : E → F) s) = 0 := by
    rw [eSupNormOn_congr s (he j),eSupNormOn_zero]
  have hH : eHolderSeminormOn s a (iteratedFDerivWithin ℝ k (0 : E → F) s) = 0 := by
    rw [eHolderSeminormOn_congr s a (he k),eHolderSeminormOn_zero]
  simp only [eScaledHolderNorm,hS,hH,mul_zero,Finset.sum_const_zero,zero_add]

/-- Exact scalar homogeneity of the ORIGINAL complete source quantity. -/
theorem eScaledHolderNorm_smul (s : Set E) (hs : UniqueDiffOn ℝ s) (k : ℕ) (a r b : ℝ)
    {u : E → F} (hu : ContDiffOn ℝ k u s) :
    eScaledHolderNorm s k a r (b • u) = ENNReal.ofReal |b| * eScaledHolderNorm s k a r u := by
  have he (j : ℕ) (hj : j ≤ k) : EqOn
      (iteratedFDerivWithin ℝ j (b • u) s) (fun x => b • iteratedFDerivWithin ℝ j u s x) s := by
    intro x hx
    exact iteratedFDerivWithin_const_smul_apply ((hu.of_le (by exact_mod_cast hj)) x hx) hs hx
  have hS (j : ℕ) (hj : j ≤ k) : eSupNormOn s (iteratedFDerivWithin ℝ j (b • u) s) =
      ENNReal.ofReal |b| * eSupNormOn s (iteratedFDerivWithin ℝ j u s) := by
    rw [eSupNormOn_congr s (he j hj),eSupNormOn_smul]
  have hH : eHolderSeminormOn s a (iteratedFDerivWithin ℝ k (b • u) s) =
      ENNReal.ofReal |b| * eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) := by
    rw [eHolderSeminormOn_congr s a (he k (le_refl k)),eHolderSeminormOn_smul]
  unfold eScaledHolderNorm
  rw [hH,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hS j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    ring
  · ring

theorem memScaledHolder_zero (s : Set E) (hs : UniqueDiffOn ℝ s) (k : ℕ) {a r : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) : MemScaledHolder s k a r (0 : E → F) := by
  refine ⟨ha,ha1,hr,contDiffOn_const,?_⟩
  rw [eScaledHolderNorm_zero s hs k a r]
  exact ENNReal.zero_lt_top

theorem MemScaledHolder.const_smul {s : Set E} (hs : UniqueDiffOn ℝ s) {k : ℕ} {a r : ℝ}
    {u : E → F} (hu : MemScaledHolder s k a r u) (b : ℝ) : MemScaledHolder s k a r (b • u) := by
  refine ⟨hu.1,hu.2.1,hu.2.2.1,ContDiffOn.const_smul b hu.2.2.2.1,?_⟩
  rw [eScaledHolderNorm_smul s hs k a r b hu.2.2.2.1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2.2.2.2

theorem scaledHolderNorm_smul (s : Set E) (hs : UniqueDiffOn ℝ s) {k : ℕ} {a r : ℝ}
    {u : E → F} (hu : MemScaledHolder s k a r u) (b : ℝ) :
    scaledHolderNorm s k a r (b • u) = ‖b‖ * scaledHolderNorm s k a r u := by
  unfold scaledHolderNorm
  rw [eScaledHolderNorm_smul s hs k a r b hu.2.2.2.1,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg b),Real.norm_eq_abs]

/-- The genuine finite quantity is definite ON the original domain, not
on arbitrary ambient extensions. Empty domains are also handled correctly. -/
theorem scaledHolderNorm_eq_zero_iff (s : Set E) (hs : UniqueDiffOn ℝ s) {k : ℕ} {a r : ℝ}
    {u : E → F} (hu : MemScaledHolder s k a r u) :
    scaledHolderNorm s k a r u = 0 ↔ EqOn u 0 s := by
  constructor
  · intro h0 x hx
    have he : eScaledHolderNorm s k a r u = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hu.2.2.2.2.ne
    have hh := (ofReal_norm_le_eSupNormOn s u x hx).trans (eSupNormOn_le_eScaledHolderNorm s k a r u)
    rw [he] at hh
    have hn : ‖u x‖ ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hh zero_le)
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  · intro he
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr s k a r he,eScaledHolderNorm_zero s hs k a r,ENNReal.toReal_zero]


end SteklovLean.Realization.Finite.ScaledHolder


