module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Bounded Lipschitz functions in the complete same-exponent Hölder carrier -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder

theorem bounded_lipschitz_holder {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : X → ℝ) {M L : ℝ}
    (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) (x y : X) :
    |F x-F y| ≤ max (2*M) L * dist x y ^ (α : ℝ) := by
  by_cases hd : dist x y ≤ 1
  · have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using!
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd α.property hα1
    exact (hL x y).trans ((mul_le_mul_of_nonneg_left hp hL0).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · have hp : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := by
      simpa only [Real.rpow_zero] using!
        Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hd)) α.property
    have hb : |F x-F y| ≤ 2*M := (abs_sub (F x) (F y)).trans (by linarith [hM x, hM y])
    have hm : 0 ≤ M := (abs_nonneg (F x)).trans (hM x)
    exact hb.trans ((le_mul_of_one_le_right (by positivity : 0 ≤ 2*M) hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

def boundedLipschitzBCF {X : Type*} [MetricSpace X] (F : C(X, ℝ))
    (M : ℝ) (hM : ∀ x, |F x| ≤ M) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound F (2*M) (fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub (F x) (F y)).trans (by linarith [hM x, hM y]))

def boundedLipschitzHolderSource {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M L : ℝ)
    (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) : Source X α :=
  ofBounded (boundedLipschitzBCF F M hM) (max (2*M) L)
    (bounded_lipschitz_holder hα1 F hM hL0 hL)

@[simp] theorem boundedLipschitzHolderSource_values {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M L : ℝ)
    (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) (x : X) :
    values (boundedLipschitzHolderSource hα1 F M L hM hL0 hL) x = F x := rfl

theorem norm_boundedLipschitzHolderSource_le {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M L : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) :
    ‖boundedLipschitzHolderSource hα1 F M L hM hL0 hL‖ ≤ max (2*M) L := by
  apply (norm_ofBounded_le _ (hL0.trans (le_max_right _ _)) _).trans
  apply max_le
  · apply le_trans _ (show M ≤ max (2*M) L by linarith [le_max_left (2*M) L])
    exact (BoundedContinuousFunction.norm_le hM0).mpr hM
  · exact le_refl _

end Steklov.Realization.Analytic.Holder
