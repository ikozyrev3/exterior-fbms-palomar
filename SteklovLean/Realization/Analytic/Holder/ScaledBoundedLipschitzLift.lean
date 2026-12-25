module

public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.SourceExtension

@[expose] public section

/-! A radius-sensitive interpolation estimate. The scale is arbitrary and positive;
no compactness or regularity of a boundary is assumed. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder

theorem bounded_lipschitz_holder_max_at_scale {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : X → ℝ) {M L R : ℝ}
    (hR : 0 < R) (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) (x y : X) :
    |F x-F y| ≤ max (2*M) (L*R) * (dist x y / R) ^ (α : ℝ) := by
  have hq0 : 0 ≤ dist x y / R := div_nonneg dist_nonneg hR.le
  by_cases hd : dist x y / R ≤ 1
  · have hp : dist x y / R ≤ (dist x y / R) ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using!
        Real.rpow_le_rpow_of_exponent_ge' hq0 hd α.property hα1
    calc
      |F x-F y| ≤ L * dist x y := hL x y
      _ = (L*R) * (dist x y / R) := by field_simp
      _ ≤ (L*R) * (dist x y / R) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hL0 hR.le)
      _ ≤ max (2*M) (L*R) * (dist x y / R) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hq0 _)
  · have hp : (1 : ℝ) ≤ (dist x y / R) ^ (α : ℝ) := by
      simpa only [Real.rpow_zero] using!
        Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hd)) α.property
    have hm : 0 ≤ M := (abs_nonneg (F x)).trans (hM x)
    calc
      |F x-F y| ≤ 2*M := (abs_sub (F x) (F y)).trans (by linarith [hM x, hM y])
      _ ≤ (2*M) * (dist x y / R) ^ (α : ℝ) :=
        le_mul_of_one_le_right (by positivity) hp
      _ ≤ max (2*M) (L*R) * (dist x y / R) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq0 _)

theorem bounded_lipschitz_holder_scaled_constant {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : X → ℝ) {M L R : ℝ}
    (hR : 0 < R) (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) (x y : X) :
    |F x-F y| ≤ (max (2*M) (L*R) / R ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
  have h := bounded_lipschitz_holder_max_at_scale hα1 F hR hM hL0 hL x y
  rw [Real.div_rpow dist_nonneg hR.le] at h
  convert h using 1; ring

def scaledBoundedLipschitzHolderSource {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M L R : ℝ)
    (hR : 0 < R) (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) : Source X α :=
  ofBounded (boundedLipschitzBCF F M hM) (max (2*M) (L*R) / R ^ (α : ℝ))
    (bounded_lipschitz_holder_scaled_constant hα1 F hR hM hL0 hL)

@[simp] theorem scaledBoundedLipschitzHolderSource_values {X : Type*} [MetricSpace X]
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M L R : ℝ)
    (hR : 0 < R) (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) (x : X) :
    values (scaledBoundedLipschitzHolderSource hα1 F M L R hR hM hL0 hL) x = F x := rfl


theorem scaledNorm_scaledBoundedLipschitzHolderSource_le {X : Type*} [MetricSpace X]
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) (M L R : ℝ)
    (hR : 0 < R) (hM0 : 0 ≤ M) (hM : ∀ x, |F x| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |F x-F y| ≤ L * dist x y) :
    sourceScaledHolderNorm R
      (scaledBoundedLipschitzHolderSource hα1 F M L R hR hM hL0 hL) ≤
      M + max (2*M) (L*R) := by
  let q := scaledBoundedLipschitzHolderSource hα1 F M L R hR hM hL0 hL
  have hv : ‖values q‖ ≤ M := (BoundedContinuousFunction.norm_le hM0).mpr hM
  have hC : 0 ≤ max (2*M) (L*R) / R ^ (α : ℝ) := by positivity
  have hh : HolderWith ⟨max (2*M) (L*R) / R ^ (α : ℝ), hC⟩ α (values q) :=
    holderWith_of_real_bound _
      (bounded_lipschitz_holder_scaled_constant hα1 F hR hM hL0 hL)
  have hq := norm_quotient_le_holderConstant q hh
  rw [sourceScaledHolderNorm_eq]
  calc
    _ ≤ M + R ^ (α : ℝ) * (max (2*M) (L*R) / R ^ (α : ℝ)) :=
      add_le_add hv (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hR.le _))
    _ = M + max (2*M) (L*R) := by
      congr 1
      exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'

/-- A first-order pole residual has no extra radius loss in the scaled norm.
This theorem requires a genuine joint Lipschitz estimate on the source domain. -/
theorem scaledNorm_firstOrderPoleResidual_le {X : Type*} [MetricSpace X]
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (F : C(X, ℝ)) {C R : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hM : ∀ x, |F x| ≤ C/R)
    (hL : ∀ x y, |F x-F y| ≤ (C/R^2) * dist x y) :
    sourceScaledHolderNorm R
      (scaledBoundedLipschitzHolderSource hα1 F (C/R) (C/R^2) R hR hM
        (div_nonneg hC (sq_nonneg R)) hL) ≤ 3*C/R := by
  have h := scaledNorm_scaledBoundedLipschitzHolderSource_le hα1 F
    (C/R) (C/R^2) R hR (div_nonneg hC hR.le) hM
    (div_nonneg hC (sq_nonneg R)) hL
  have he : (C/R^2)*R = C/R := by field_simp
  have hm : max (2*(C/R)) (C/R) = 2*(C/R) :=
    max_eq_left (by nlinarith [div_nonneg hC hR.le])
  calc
    _ ≤ C/R + max (2*(C/R)) ((C/R^2)*R) := h
    _ = 3*C/R := by rw [he, hm]; ring

end Steklov.Realization.Analytic.Holder
