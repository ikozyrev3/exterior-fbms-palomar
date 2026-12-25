module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Harmonic.Poisson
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
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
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
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift

@[expose] public section

/-! Actual normed-valued circle differentiation controls intrinsic-angle
Lipschitz and same-exponent Holder differences, including operator fields. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set
local instance localInstance_606be744_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem normed_circle_lipschitz_of_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : AddCircle (2*Real.pi)→E) {L : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => F (y : AddCircle (2*Real.pi))) (G (x : AddCircle (2*Real.pi))) x)
    (hb : ∀ θ, ‖G θ‖≤L) (θ φ : AddCircle (2*Real.pi)) : ‖F θ-F φ‖≤L*dist θ φ := by
  obtain ⟨h,he,hdist⟩ := exists_circle_difference_lift θ φ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hD (t : ℝ) : HasDerivAt (fun y : ℝ => F ((x-y : ℝ) : AddCircle (2*Real.pi)))
      (-G ((x-t : ℝ) : AddCircle (2*Real.pi))) t := by
    convert! (hd (x-t)).scomp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)) using 1
    simp
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t∈(univ : Set ℝ)) => (hD t).hasDerivWithinAt)
    (fun t (_ : t∈(univ : Set ℝ)) => by simpa only [norm_neg] using hb ((x-t : ℝ) : AddCircle (2*Real.pi)))
    convex_univ (mem_univ (0 : ℝ)) (mem_univ h)
  have he' : ((x-h : ℝ) : AddCircle (2*Real.pi))=φ := by rw [AddCircle.coe_sub]; exact he
  simpa only [he',sub_zero,Real.norm_eq_abs,hdist,norm_sub_rev] using! hm

theorem normed_bounded_lipschitz_holder {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (F : X→E) {M L : ℝ} (hM : 0≤M) (hL : 0≤L)
    (hb : ∀ x, ‖F x‖≤M) (hl : ∀ x y, ‖F x-F y‖≤L*dist x y) (x y : X) :
    ‖F x-F y‖≤(2*M+L)*dist x y^(α : ℝ) := by
  by_cases hd : dist x y≤1
  · have hp : dist x y≤dist x y^(α : ℝ) := by
      simpa only [Real.rpow_one] using! Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd α.property hα1
    exact (hl x y).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith : L≤2*M+L) (Real.rpow_nonneg dist_nonneg _)))
  · have hpow := Real.one_le_rpow (le_of_not_ge hd) α.coe_nonneg
    have hn : ‖F x-F y‖≤2*M := (norm_sub_le _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (by ring))
    exact hn.trans ((le_mul_of_one_le_right (by positivity : (0 : ℝ)≤2*M) hpow).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2*M≤2*M+L) (Real.rpow_nonneg dist_nonneg _)))

end Steklov.Realization.Analytic
