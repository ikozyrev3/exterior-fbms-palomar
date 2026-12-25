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

/- Uniform coefficient bounds for the article's Jacobi and Robin operators. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace SteklovLean.Realization.Finite

open Polynomial

/-- Polynomial profile for successive derivatives of the exact article
Jacobi potential `2 sech^2 t`. -/
def annulusPotentialDerivativePolynomial : ℕ → Polynomial ℝ
  | 0 => 2 * (1 - Polynomial.X ^ 2)
  | n + 1 => (1 - Polynomial.X ^ 2) *
      (annulusPotentialDerivativePolynomial n).derivative

/-- The sum of absolute values of the coefficients, a concrete uniform bound
for a polynomial on `[-1,1]`. -/
def polynomialCoefficientL1 (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

theorem polynomial_eval_abs_le_coefficientL1 (p : Polynomial ℝ) (x : ℝ)
    (hx : |x| ≤ 1) : |p.eval x| ≤ polynomialCoefficientL1 p := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
  calc
    |∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i| ≤
        ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ polynomialCoefficientL1 p := by
      unfold polynomialCoefficientL1
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

theorem tanh_hasDerivAt (t : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hdiv := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh
  have hfunc : (fun x : ℝ => Real.tanh x) =ᶠ[𝓝 t] (Real.sinh / Real.cosh) :=
    Filter.Eventually.of_forall fun x => Real.tanh_eq_sinh_div_cosh x
  have hcs : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hcoef :
      (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
        (Real.cosh t)⁻¹ ^ 2 := by
    rw [hcs]
    simp [div_eq_mul_inv, inv_pow]
  exact hdiv.congr_of_eventuallyEq hfunc |>.congr_deriv hcoef

theorem tanh_sech_identity (t : ℝ) :
    1 - Real.tanh t ^ 2 = (Real.cosh t)⁻¹ ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hcosh]
  nlinarith [Real.cosh_sq_sub_sinh_sq t]

theorem iteratedDeriv_annulusPotential_eq_polynomial (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => 2 / Real.cosh s ^ 2) t =
      (annulusPotentialDerivativePolynomial n).eval (Real.tanh t) := by
  induction n generalizing t with
  | zero =>
      simp only [iteratedDeriv_zero]
      calc
        2 / Real.cosh t ^ 2 = 2 * (Real.cosh t)⁻¹ ^ 2 := by
          simp [div_eq_mul_inv, inv_pow]
        _ = 2 * (1 - Real.tanh t ^ 2) := by rw [tanh_sech_identity]
        _ = (annulusPotentialDerivativePolynomial 0).eval (Real.tanh t) := by
          simp [annulusPotentialDerivativePolynomial]
  | succ n ih =>
      have hIter : iteratedDeriv n (fun s : ℝ => 2 / Real.cosh s ^ 2) =
          fun s => (annulusPotentialDerivativePolynomial n).eval (Real.tanh s) := by
        funext s
        exact ih s
      rw [iteratedDeriv_succ, hIter]
      let P := annulusPotentialDerivativePolynomial n
      have hP : DifferentiableAt ℝ (fun x : ℝ => P.eval x) (Real.tanh t) := by
        fun_prop
      have hT : DifferentiableAt ℝ Real.tanh t := (tanh_hasDerivAt t).differentiableAt
      change deriv ((fun x : ℝ => P.eval x) ∘ Real.tanh) t = _
      rw [deriv_comp t hP hT]
      have hPderiv : deriv (fun x : ℝ => P.eval x) = fun x => P.derivative.eval x := by
        funext x
        exact P.deriv
      rw [hPderiv, (tanh_hasDerivAt t).deriv, ← tanh_sech_identity]
      change P.derivative.eval (Real.tanh t) * (1 - Real.tanh t ^ 2) =
        (annulusPotentialDerivativePolynomial (n + 1)).eval (Real.tanh t)
      simp [annulusPotentialDerivativePolynomial, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- Every derivative of the exact zeroth-order Jacobi coefficient is bounded
on the whole annulus by a finite constant depending only on its order. In
particular the bound is independent of the annulus parameter `c` and of the
position `t`. -/
theorem annulusJacobiPotential_iteratedDeriv_bound (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (fun s : ℝ => 2 / Real.cosh s ^ 2) t| ≤
      polynomialCoefficientL1 (annulusPotentialDerivativePolynomial n) := by
  rw [iteratedDeriv_annulusPotential_eq_polynomial]
  exact polynomial_eval_abs_le_coefficientL1 _ _ (Real.abs_tanh_lt_one _).le


end SteklovLean.Realization.Finite


