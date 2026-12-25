module

public import SteklovLean.Realization.Analytic.Holder.CircleHolder
public import SteklovLean.Realization.Analytic.NeckHarmonicDirichlet

@[expose] public section

/-! # Frequency-explicit Hölder norms of actual circle harmonics
The circle metric is the quotient metric, not a lift-distance surrogate.
-/
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem circle_nsmul_dist_le (n : ℕ) (x y : AddCircle (2 * Real.pi)) :
    dist (n • x) (n • y) ≤ (n : ℝ) * dist x y := by
  rw [dist_eq_norm, ← nsmul_sub]
  simpa only [dist_eq_norm] using (norm_nsmul_le (a := x - y) (n := n))

theorem circleCosine_nat_eq_first (n : ℕ) (x : AddCircle (2 * Real.pi)) :
    circleCosine (2 * Real.pi) (n : ℤ) x = circleCosine (2 * Real.pi) 1 (n • x) := by
  simp [circleCosine, fourier_apply]

theorem circleSine_nat_eq_first (n : ℕ) (x : AddCircle (2 * Real.pi)) :
    circleSine (2 * Real.pi) (n : ℤ) x = circleSine (2 * Real.pi) 1 (n • x) := by
  simp [circleSine, fourier_apply]

theorem circleCosine_nat_holder (n : ℕ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (x y : AddCircle (2 * Real.pi)) :
    |circleCosine (2 * Real.pi) (n : ℤ) x - circleCosine (2 * Real.pi) (n : ℤ) y| ≤
      (2 * (n : ℝ) ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
  rw [circleCosine_nat_eq_first, circleCosine_nat_eq_first]
  calc
    _ ≤ 2 * dist (n • x) (n • y) ^ (α : ℝ) := unitCircleCosine_holder α hα _ _
    _ ≤ 2 * ((n : ℝ) * dist x y) ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dist_nonneg) (circle_nsmul_dist_le n x y) α.coe_nonneg) (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by positivity) (dist_nonneg)]; ring

theorem circleSine_nat_holder (n : ℕ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (x y : AddCircle (2 * Real.pi)) :
    |circleSine (2 * Real.pi) (n : ℤ) x - circleSine (2 * Real.pi) (n : ℤ) y| ≤
      (2 * (n : ℝ) ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
  rw [circleSine_nat_eq_first, circleSine_nat_eq_first]
  calc
    _ ≤ 2 * dist (n • x) (n • y) ^ (α : ℝ) := unitCircleSine_holder α hα _ _
    _ ≤ 2 * ((n : ℝ) * dist x y) ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dist_nonneg) (circle_nsmul_dist_le n x y) α.coe_nonneg) (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by positivity) (dist_nonneg)]; ring

theorem realAngularMode_nat_holder (sine : Bool) (n : ℕ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (x y : AddCircle (2 * Real.pi)) :
    |realAngularMode (2 * Real.pi) sine (n : ℤ) x - realAngularMode (2 * Real.pi) sine (n : ℤ) y| ≤
      (2 * (n : ℝ) ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
  cases sine
  · exact circleCosine_nat_holder n α hα x y
  · exact circleSine_nat_holder n α hα x y

def realAngularModeBounded (sine : Bool) (n : ℕ) : AddCircle (2 * Real.pi) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (realAngularMode (2 * Real.pi) sine (n : ℤ))
    (Neck.continuous_realAngularMode sine _) 1 (by
      intro x
      rw [Real.norm_eq_abs]
      cases sine
      · exact abs_circleCosine_le_one _ _ _
      · exact abs_circleSine_le_one _ _ _)

def realAngularModeSource (sine : Bool) (n : ℕ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    Source (AddCircle (2 * Real.pi)) α :=
  ofBounded (realAngularModeBounded sine n) (2 * (n : ℝ) ^ (α : ℝ))
    (realAngularMode_nat_holder sine n α hα)

theorem realAngularModeSource_values (sine : Bool) (n : ℕ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (x : AddCircle (2 * Real.pi)) :
    values (realAngularModeSource sine n α hα) x = realAngularMode (2 * Real.pi) sine (n : ℤ) x := rfl

theorem norm_realAngularModeSource_le (sine : Bool) {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    ‖realAngularModeSource sine n α hα‖ ≤ 2 * (n : ℝ) ^ (α : ℝ) := by
  have h1 : 1 ≤ (n : ℝ) ^ (α : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) α.coe_nonneg
  apply (norm_ofBounded_le (realAngularModeBounded sine n) (by positivity) _).trans
  apply max_le
  · have hb : ‖realAngularModeBounded sine n‖ ≤ 1 := by
      unfold realAngularModeBounded
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by norm_num : (0 : ℝ) ≤ 1) _
    linarith
  · exact le_rfl

end Steklov.Realization.Analytic.Holder
