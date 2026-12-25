module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.Analysis.Normed.Group.Tannery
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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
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
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Exact nonnegative cosine-defect sum on one full period. -/
theorem boundary_cosine_defect_sum {θ : ℝ} (hθ : |θ| ≤ 2*Real.pi) :
    (∑' k : ℕ, (1-Real.cos (((k+1:ℕ):ℝ)*θ)) / (((k+1:ℕ):ℝ)^2)) =
      Real.pi*|θ|/2-θ^2/4 := by
  have hpoly (x : ℝ) :
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x^2-x+1/6 := by
    norm_num [Polynomial.bernoulli,Finset.sum_range_succ,Polynomial.eval_add,
      Polynomial.eval_monomial,Polynomial.map_add,Polynomial.map_monomial]
    ring
  let x := |θ|/(2*Real.pi)
  have hx : x ∈ Icc (0:ℝ) 1 := by
    constructor
    · dsimp [x]; positivity
    · dsimp [x]; exact (div_le_one₀ (by positivity : 0 < 2*Real.pi)).2 hθ
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 1) (by norm_num) hx
  have hzero := hasSum_one_div_nat_pow_mul_cos (k := 1) (by norm_num) (x := 0)
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,by norm_num⟩)
  have hcoss : Summable (fun n : ℕ => 1/(n:ℝ)^2 * Real.cos (2*Real.pi*n*x)) := by
    simpa using hcos.summable
  have hzeros : Summable (fun n : ℕ => 1/(n:ℝ)^2 * Real.cos (2*Real.pi*n*(0:ℝ))) := by
    simpa using hzero.summable
  have hsum := hzeros.sub hcoss
  have heq (n : ℕ) : Real.cos (2*Real.pi*(n:ℝ)*x) = Real.cos ((n:ℝ)*θ) := by
    have hh : 2*Real.pi*(n:ℝ)*x = (n:ℝ)*|θ| := by dsimp [x]; field_simp
    rw [hh]
    by_cases ht : 0 ≤ θ
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht),mul_neg,Real.cos_neg]
  have hf : (fun n : ℕ => 1/(n:ℝ)^2 * Real.cos (2*Real.pi*n*(0:ℝ)) -
      1/(n:ℝ)^2 * Real.cos (2*Real.pi*n*x)) =
      (fun n : ℕ => (1-Real.cos ((n:ℝ)*θ))/(n:ℝ)^2) := by
    funext n
    rw [heq]
    simp only [mul_zero,Real.cos_zero,mul_one]
    ring
  rw [hf] at hsum
  have hv : (∑' n : ℕ, (1-Real.cos ((n:ℝ)*θ))/(n:ℝ)^2) =
      Real.pi*|θ|/2-θ^2/4 := by
    rw [← hf,Summable.tsum_sub hzeros hcoss,hzero.tsum_eq,hcos.tsum_eq]
    norm_num [hpoly]
    dsimp [x]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    nlinarith [sq_abs θ]
  have hshift' := hsum.tsum_eq_zero_add
  simp only [Nat.cast_zero,zero_mul,Real.cos_zero,sub_self,zero_pow,zero_div,zero_add] at hshift'
  exact hshift'.symm.trans hv


end SteklovLean.Realization.Finite


