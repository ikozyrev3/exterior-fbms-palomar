module

public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift

@[expose] public section

/-! # Sharp same-exponent Hölder bounds from a frequency-scaled Lipschitz estimate -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

/-- The factor k^alpha, rather than k, is essential for summing the actual
C²,alpha boundary coefficients without a loss of exponent. -/
theorem frequency_holder_bound {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : X → ℝ) {M k : ℝ} (hM0 : 0 ≤ M) (hk : 0 < k)
    (hM : ∀ x, |F x| ≤ M) (hL : ∀ x y, |F x-F y| ≤ M*k*dist x y) (x y : X) :
    |F x-F y| ≤ (2*M*k^(α : ℝ))*dist x y^(α : ℝ) := by
  have he : (k*dist x y)^(α : ℝ) = k^(α : ℝ)*dist x y^(α : ℝ) :=
    Real.mul_rpow hk.le dist_nonneg
  by_cases hd : k*dist x y ≤ 1
  · have hp : k*dist x y ≤ (k*dist x y)^(α : ℝ) := by
      simpa only [Real.rpow_one] using!
        Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg hk.le dist_nonneg) hd α.property hα1
    have h := mul_le_mul_of_nonneg_left hp hM0
    have hb := hL x y
    rw [he] at h
    nlinarith [mul_nonneg hM0 (show 0 ≤ k^(α : ℝ)*dist x y^(α : ℝ) by positivity)]
  · have hp : (1 : ℝ) ≤ (k*dist x y)^(α : ℝ) := by
      simpa only [Real.rpow_zero] using!
        Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hd)) α.property
    have hb : |F x-F y| ≤ 2*M := (abs_sub (F x) (F y)).trans (by linarith [hM x,hM y])
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*M by positivity)
    rw [he] at h
    nlinarith

def frequencyHolderSource {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M k : ℝ) (hM0 : 0 ≤ M) (hk : 0 < k)
    (hM : ∀ x, |F x| ≤ M) (hL : ∀ x y, |F x-F y| ≤ M*k*dist x y) : Source X α :=
  ofBounded (boundedLipschitzBCF F M hM) (2*M*k^(α : ℝ))
    (frequency_holder_bound hα1 F hM0 hk hM hL)

@[simp] theorem frequencyHolderSource_values {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M k : ℝ) (hM0 : 0 ≤ M) (hk : 0 < k)
    (hM : ∀ x, |F x| ≤ M) (hL : ∀ x y, |F x-F y| ≤ M*k*dist x y) (x : X) :
    values (frequencyHolderSource hα1 F M k hM0 hk hM hL) x = F x := rfl

theorem norm_frequencyHolderSource_le {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M k : ℝ) (hM0 : 0 ≤ M) (hk : 1 ≤ k)
    (hM : ∀ x, |F x| ≤ M) (hL : ∀ x y, |F x-F y| ≤ M*k*dist x y) :
    ‖frequencyHolderSource hα1 F M k hM0 (by linarith) hM hL‖ ≤ 2*M*k^(α : ℝ) := by
  have hp : (1 : ℝ) ≤ k^(α : ℝ) := by
    simpa only [Real.rpow_zero] using! Real.rpow_le_rpow_of_exponent_le hk α.property
  apply (norm_ofBounded_le _ (by positivity) _).trans
  apply max_le
  · have hb : ‖boundedLipschitzBCF F M hM‖ ≤ M := (BoundedContinuousFunction.norm_le hM0).mpr hM
    apply hb.trans
    nlinarith
  · exact le_refl _

end Steklov.Realization.Analytic.Holder
