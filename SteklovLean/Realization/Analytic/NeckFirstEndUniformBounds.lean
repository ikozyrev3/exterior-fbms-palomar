module

public import SteklovLean.Realization.Analytic.NeckFirstDNError
public import SteklovLean.Realization.Analytic.NeckFirstExponentialProfiles

@[expose] public section

/-! # Length-independent actual first-mode end-solution bounds -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

def firstCoreGrowthConstant (χ : ForceProfileCutoff) : ℝ :=
  (exists_firstCoreCauchy_exp_bound χ).choose

theorem firstCoreGrowthConstant_nonneg (χ : ForceProfileCutoff) : 0 ≤ firstCoreGrowthConstant χ :=
  (exists_firstCoreCauchy_exp_bound χ).choose_spec.1

theorem firstCoreGrowthConstant_bound (χ : ForceProfileCutoff) (t : ℝ) :
    |firstCoreCauchy χ t|+|firstCauchyDerivative (fullCoreSource χ) t| ≤ firstCoreGrowthConstant χ*Real.exp |t| :=
  (exists_firstCoreCauchy_exp_bound χ).choose_spec.2 t

theorem firstEndOddCoefficient_bound {S : ℝ} (hS : 1 ≤ S) (a b : ℝ) :
    |firstEndOddCoefficient S a b| ≤ 2*(|a|+|b|)*Real.exp (-S) := by
  have hg : 0 < firstGrowing S := firstGrowing_pos (by linarith)
  have hc : Real.exp (-S)*Real.exp S = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  unfold firstEndOddCoefficient
  rw [abs_div,abs_of_pos hg,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ hg).mpr
  calc
    |b-a|/2 ≤ (|a|+|b|)/2 := by
      have h := norm_sub_le b a
      simp only [Real.norm_eq_abs] at h
      linarith
    _ = (2*(|a|+|b|)*Real.exp (-S))*(Real.exp S/4) := by
      calc
        _ = (|a|+|b|)*(Real.exp (-S)*Real.exp S)/2 := by rw [hc]; ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstGrowing_lower hS) (by positivity)

theorem exp_neg_length_mul_exp_abs_le_one {S : ℝ} (t : Set.Icc (-S) S) :
    Real.exp (-S)*Real.exp |t.val| ≤ 1 := by
  rw [← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have ht := abs_le.mpr t.property
  linarith

def firstEndC1UniformConstant (χ : ForceProfileCutoff) : ℝ := 16*Real.pi*firstCoreGrowthConstant χ+10

theorem firstEndC1UniformConstant_nonneg (χ : ForceProfileCutoff) : 0 ≤ firstEndC1UniformConstant χ := by
  dsimp [firstEndC1UniformConstant]
  have hK := firstCoreGrowthConstant_nonneg χ
  positivity

theorem firstEndSolution_c1_uniform (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) (t : Set.Icc (-S) S) :
    |firstEndSolution χ S a b t.val| + |firstEndSolutionDerivative χ S a b t.val| ≤
      firstEndC1UniformConstant χ*(|a|+|b|) := by
  have hdata : 0 ≤ |a|+|b| := by positivity
  have hc := firstEndCoefficient_bound χ hS a b
  have hd := firstEndOddCoefficient_bound (firstDNThreshold_one_le.trans hS) a b
  have hW := firstCoreGrowthConstant_bound χ t.val
  have hG : |firstGrowing t.val|+|firstGrowingDerivative t.val| ≤ 5*Real.exp |t.val| := by
    linarith [abs_firstGrowing_le_exp t.val,abs_firstGrowingDerivative_le_exp t.val]
  have hcw := mul_le_mul hc hW (by positivity : 0 ≤ |firstCoreCauchy χ t.val|+|firstCauchyDerivative (fullCoreSource χ) t.val|)
    (by positivity : 0 ≤ 16*Real.pi*(|a|+|b|)*Real.exp (-S))
  have hdg := mul_le_mul hd hG (by positivity : 0 ≤ |firstGrowing t.val|+|firstGrowingDerivative t.val|)
    (by positivity : 0 ≤ 2*(|a|+|b|)*Real.exp (-S))
  have hE := exp_neg_length_mul_exp_abs_le_one t
  have hcw' : |firstEndCoefficient χ S a b| * (|firstCoreCauchy χ t.val|+|firstCauchyDerivative (fullCoreSource χ) t.val|) ≤
      (16*Real.pi*firstCoreGrowthConstant χ)*(|a|+|b|) := by
    apply hcw.trans
    calc
      _ = ((16*Real.pi*firstCoreGrowthConstant χ)*(|a|+|b|))*(Real.exp (-S)*Real.exp |t.val|) := by ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hE
          (by have hK := firstCoreGrowthConstant_nonneg χ; positivity)
  have hdg' : |firstEndOddCoefficient S a b| * (|firstGrowing t.val|+|firstGrowingDerivative t.val|) ≤ 10*(|a|+|b|) := by
    apply hdg.trans
    calc
      _ = (10*(|a|+|b|))*(Real.exp (-S)*Real.exp |t.val|) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (by positivity)
  have h0 := abs_add_le (firstEndCoefficient χ S a b*firstCoreCauchy χ t.val)
    (firstEndOddCoefficient S a b*firstGrowing t.val)
  have h1 := abs_add_le (firstEndCoefficient χ S a b*firstCauchyDerivative (fullCoreSource χ) t.val)
    (firstEndOddCoefficient S a b*firstGrowingDerivative t.val)
  simp only [abs_mul] at h0 h1
  unfold firstEndSolution firstEndSolutionDerivative firstEndC1UniformConstant
  nlinarith only [h0,h1,hcw',hdg']

end Steklov.Realization.Analytic.Neck
