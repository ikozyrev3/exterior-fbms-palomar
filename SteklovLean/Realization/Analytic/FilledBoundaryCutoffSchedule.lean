module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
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
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! A concrete nested radial cutoff schedule retaining the boundary unit
patch. Its actual compatible jet norms have explicit geometric growth. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledBoundaryCutoffLeft (a : ℝ) (n : ℕ) : ℝ := a-1+(1/2 : ℝ)^n
def filledBoundaryCutoffRight (a : ℝ) (n : ℕ) : ℝ := a+2-(1/2 : ℝ)^n
def filledBoundaryCutoffInverseWidth (n : ℕ) : ℝ := 8*(2 : ℝ)^n

theorem filledBoundaryCutoff_half_pow (n : ℕ) :
    0<(1/2 : ℝ)^n ∧ (1/2 : ℝ)^n≤1 :=
  ⟨pow_pos (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem filledBoundaryCutoffInverseWidth_one_le (n : ℕ) : 1≤filledBoundaryCutoffInverseWidth n := by
  have h : 1≤(2 : ℝ)^n := one_le_pow₀ (by norm_num)
  unfold filledBoundaryCutoffInverseWidth
  linarith

theorem filledBoundaryCutoff_retains_unit (a : ℝ) (n : ℕ) :
    filledBoundaryCutoffLeft a n≤a ∧ a+1≤filledBoundaryCutoffRight a n := by
  have h := (filledBoundaryCutoff_half_pow n).2
  unfold filledBoundaryCutoffLeft filledBoundaryCutoffRight
  constructor <;> linarith

theorem filledBoundaryCutoff_ordered (a : ℝ) (n : ℕ) :
    filledBoundaryCutoffLeft a n≤filledBoundaryCutoffRight a n := by
  obtain ⟨hl,hr⟩ := filledBoundaryCutoff_retains_unit a n
  linarith

theorem filledBoundaryCutoff_nested (a : ℝ) (n : ℕ) :
    filledBoundaryCutoffLeft a (n+1)≤filledBoundaryCutoffLeft a n ∧
    filledBoundaryCutoffRight a n≤filledBoundaryCutoffRight a (n+1) := by
  have h := (filledBoundaryCutoff_half_pow n).1
  unfold filledBoundaryCutoffLeft filledBoundaryCutoffRight
  rw [pow_succ]
  constructor <;> nlinarith only [h]

theorem filledBoundaryCutoff_gaps (a : ℝ) (n : ℕ) :
    filledBoundaryCutoffInverseWidth n*(filledBoundaryCutoffLeft a n-filledBoundaryCutoffLeft a (n+1))=4 ∧
    filledBoundaryCutoffInverseWidth n*(filledBoundaryCutoffRight a (n+1)-filledBoundaryCutoffRight a n)=4 := by
  have he : (2 : ℝ)^n*(1/2 : ℝ)^n=1 := by rw [← mul_pow]; norm_num
  unfold filledBoundaryCutoffInverseWidth filledBoundaryCutoffLeft filledBoundaryCutoffRight
  rw [pow_succ]
  constructor <;> nlinarith only [he]

theorem filledBoundaryCutoff_outer_strip (a : ℝ) (n : ℕ) {t : ℝ}
    (ht : t∈Icc (filledBoundaryCutoffLeft a (n+1)-1/4) (filledBoundaryCutoffRight a (n+1)+1/4)) :
    t∈Icc (a-2) (a+3) := by
  have hp := (filledBoundaryCutoff_half_pow (n+1)).1
  change a-1+(1/2 : ℝ)^(n+1)-1/4≤t ∧ t≤a+2-(1/2 : ℝ)^(n+1)+1/4 at ht
  constructor <;> linarith [ht.1,ht.2]

theorem filledBoundaryCutoff_outer_support_gap (n : ℕ) :
    2<filledBoundaryCutoffInverseWidth (n+1)*(1/4) := by
  have h : 1≤(2 : ℝ)^n := one_le_pow₀ (by norm_num)
  unfold filledBoundaryCutoffInverseWidth
  rw [pow_succ]
  nlinarith only [h]

theorem filledBoundaryCutoffInverseWidth_cube (n : ℕ) :
    (filledBoundaryCutoffInverseWidth n)^3=512*(8 : ℝ)^n := by
  unfold filledBoundaryCutoffInverseWidth
  rw [mul_pow,← pow_mul,Nat.mul_comm n 3,pow_mul]
  norm_num


end Steklov.Realization.Analytic
