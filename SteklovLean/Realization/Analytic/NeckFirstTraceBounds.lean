module

public import SteklovLean.Realization.Analytic.NeckFirstCauchy
public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! # Quantitative first-mode tail bounds
Explicit denominator lower bounds and derivative residual bounds. The fixed
threshold and constants are independent of the normalized cutoff profile.
These are scalar estimates, not angular trace-space estimates.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

theorem firstGrowingRatio_one_nonneg : 0 ≤ firstGrowingRatio 1 := by
  unfold firstGrowingRatio
  positivity

/-- A universal sufficiently-long-neck threshold. -/
def firstDNThreshold : ℝ := 1 + 8 * firstGrowingRatio 1

theorem firstDNThreshold_one_lt : 1 < firstDNThreshold := by
  have hR : 0 < firstGrowingRatio 1 := by
    unfold firstGrowingRatio
    positivity
  unfold firstDNThreshold
  linarith only [hR]

theorem firstDNThreshold_one_le : 1 ≤ firstDNThreshold := firstDNThreshold_one_lt.le

theorem firstGrowing_lower {S : ℝ} (hS : 1 ≤ S) : Real.exp S / 4 ≤ firstGrowing S := by
  have htwo : 2 ≤ Real.exp (2 * S) := by linarith [Real.add_one_le_exp (2 * S)]
  have hc : Real.exp (2 * S) * Real.exp (-S) = Real.exp S := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he := mul_le_mul_of_nonneg_right htwo (Real.exp_pos (-S)).le
  rw [hc] at he
  have hp : 0 ≤ S * firstField S := mul_nonneg (by linarith) (firstField_pos S).le
  rw [firstGrowing, Real.sinh_eq]
  nlinarith only [he, hp]

theorem firstCauchyB_core_nonneg (χ : ForceProfileCutoff) :
    0 ≤ firstCauchyB (fullCoreSource χ) 1 := by
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro t ht
  apply mul_nonneg _ (fullCoreSource_nonneg χ t)
  unfold firstGrowing
  exact add_nonneg (Real.sinh_nonneg_iff.mpr ht.1) (mul_nonneg ht.1 (firstField_pos t).le)

theorem firstCoreCauchy_lower (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) :
    Real.exp S / (32 * Real.pi) ≤ firstCoreCauchy χ S := by
  have hS1 : 1 ≤ S := firstDNThreshold_one_le.trans hS
  have hR := firstGrowingRatio_one_nonneg
  have hsmall : 16 * firstGrowingRatio 1 ≤ Real.exp (2 * S) := by
    unfold firstDNThreshold at hS
    linarith [Real.add_one_le_exp (2 * S)]
  have hc : Real.exp (2 * S) * Real.exp (-S) = Real.exp S := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (-S)).le
  rw [hc] at he
  have hb : 2 * Real.pi * firstCauchyB (fullCoreSource χ) 1 ≤ firstGrowingRatio 1 := by
    have h := firstCauchyB_core_le χ
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h
  have hbf := mul_le_mul_of_nonneg_right hb (firstField_pos S).le
  have hrf := mul_le_mul_of_nonneg_left (firstField_le_exp_neg S) hR
  have hw : (4 * Real.pi) * firstCoreCauchy χ S = firstGrowing S -
      (2 * Real.pi * firstCauchyB (fullCoreSource χ) 1) * firstField S := by
    rw [firstCoreCauchy_tail χ hS1]
    field_simp
    ring
  apply (div_le_iff₀ (by positivity : 0 < 32 * Real.pi)).2
  nlinarith only [hw, hbf, hrf, he, firstGrowing_lower hS1]

theorem abs_firstDerivative_le_field (S : ℝ) : |firstDerivative S| ≤ firstField S := by
  rw [firstDerivative, abs_mul, abs_neg, abs_of_pos (firstField_pos S)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_zeroField_le S) (firstField_pos S).le

theorem firstField_derivative_residual (S : ℝ) :
    |firstDerivative S - firstField S| ≤ 4 * Real.exp (-S) := by
  have h := abs_add_le (firstDerivative S) (-firstField S)
  simp only [← sub_eq_add_neg, abs_neg, abs_of_pos (firstField_pos S)] at h
  linarith only [h, abs_firstDerivative_le_field S, firstField_le_exp_neg S]

theorem firstGrowing_derivative_residual {S : ℝ} (hS : 0 ≤ S) :
    |firstGrowingDerivative S - firstGrowing S| ≤ 7 * (1 + S) * Real.exp (-S) := by
  have heq : firstGrowingDerivative S - firstGrowing S =
      Real.exp (-S) + firstField S + S * (firstDerivative S - firstField S) := by
    unfold firstGrowingDerivative firstGrowing
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [heq]
  have h := abs_add_le (Real.exp (-S) + firstField S) (S * (firstDerivative S - firstField S))
  rw [abs_of_pos (add_pos (Real.exp_pos _) (firstField_pos _)), abs_mul, abs_of_nonneg hS] at h
  have hm := mul_le_mul_of_nonneg_left (firstField_derivative_residual S) hS
  have hp : 0 ≤ S * Real.exp (-S) := mul_nonneg hS (Real.exp_pos _).le
  nlinarith only [h, hm, hp, firstField_le_exp_neg S, (Real.exp_pos (-S))]


theorem firstCoreCauchy_derivative_residual (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) :
    |firstCauchyDerivative (fullCoreSource χ) S - firstCoreCauchy χ S| ≤
      ((7 + 4 * firstGrowingRatio 1) / (4 * Real.pi)) * (1 + S) * Real.exp (-S) := by
  have hS0 : 0 ≤ S := by linarith
  have hR := firstGrowingRatio_one_nonneg
  have hB0 := firstCauchyB_core_nonneg χ
  have hB : firstCauchyB (fullCoreSource χ) 1 / 2 ≤ firstGrowingRatio 1 / (4 * Real.pi) := by
    calc
      _ ≤ (firstGrowingRatio 1 / (2 * Real.pi)) / 2 :=
        div_le_div_of_nonneg_right (firstCauchyB_core_le χ) (by norm_num)
      _ = _ := by ring
  have hd : firstCauchyDerivative (fullCoreSource χ) S =
      (1 / (4 * Real.pi)) * firstGrowingDerivative S -
        (firstCauchyB (fullCoreSource χ) 1 / 2) * firstDerivative S := by
    unfold firstCauchyDerivative
    rw [firstCauchyA_core_tail χ hS, firstCauchyB_core_tail χ hS]
    ring
  have heq : firstCauchyDerivative (fullCoreSource χ) S - firstCoreCauchy χ S =
      (1 / (4 * Real.pi)) * (firstGrowingDerivative S - firstGrowing S) -
        (firstCauchyB (fullCoreSource χ) 1 / 2) * (firstDerivative S - firstField S) := by
    rw [hd, firstCoreCauchy_tail χ hS]
    ring
  rw [heq]
  have htriangle := abs_add_le
    ((1 / (4 * Real.pi)) * (firstGrowingDerivative S - firstGrowing S))
    (-((firstCauchyB (fullCoreSource χ) 1 / 2) * (firstDerivative S - firstField S)))
  simp only [← sub_eq_add_neg, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * Real.pi)),
    abs_of_nonneg (div_nonneg hB0 (by norm_num : (0 : ℝ) ≤ 2))] at htriangle
  have h1 := mul_le_mul_of_nonneg_left (firstGrowing_derivative_residual hS0)
    (by positivity : 0 ≤ 1 / (4 * Real.pi))
  have h2 := mul_le_mul hB (firstField_derivative_residual S)
    (abs_nonneg (firstDerivative S - firstField S)) (div_nonneg hR (by positivity))
  have hlong : 4 * Real.exp (-S) ≤ 4 * (1 + S) * Real.exp (-S) := by
    nlinarith only [mul_nonneg hS0 (Real.exp_pos (-S)).le]
  calc
    _ ≤ (1 / (4 * Real.pi)) * |firstGrowingDerivative S - firstGrowing S| +
        (firstCauchyB (fullCoreSource χ) 1 / 2) * |firstDerivative S - firstField S| := htriangle
    _ ≤ (1 / (4 * Real.pi)) * (7 * (1 + S) * Real.exp (-S)) +
        (firstGrowingRatio 1 / (4 * Real.pi)) * (4 * Real.exp (-S)) := add_le_add h1 h2
    _ ≤ (1 / (4 * Real.pi)) * (7 * (1 + S) * Real.exp (-S)) +
        (firstGrowingRatio 1 / (4 * Real.pi)) * (4 * (1 + S) * Real.exp (-S)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlong
        (div_nonneg hR (by positivity : 0 ≤ 4 * Real.pi)))
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
