module

public import SteklovLean.Realization.Analytic.HoleCorrectionPatchSmallRadius
public import SteklovLean.Realization.Analytic.HoleSourceCorrectionLogRate

@[expose] public section

/-! Explicit rate for the source-centred full correction patch. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def holeSourcePatchLogRateConstant (α : ℝ≥0) (δ L d t N : ℝ) : ℝ :=
  25*holeResidualCorrectionLogRateConstant α d t N+
    |65*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41)*
      holeResidualSharpCompactConstant α*N|


theorem abs_holeCorrectionPatchBound_le_log_rate (α : ℝ≥0) (δ L d t R N : ℝ)
    (hR : 0≤R) :
    |holeCorrectionPatchBound α δ L d t R N|≤
      holeSourcePatchLogRateConstant α δ L d t N*R*(1+|Real.log R|)^2 := by
  let V := holeResidualCorrectionValueBound α d t R N
  let C := holeResidualCorrectionLogRateConstant α d t N
  let P := 65*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41)*
    holeResidualSharpCompactConstant α*N
  let T := (1+|Real.log R|)^2
  have hv : |V|≤C*R*T := abs_holeResidualCorrectionValueBound_le_log_rate α d t R N hR
  have hm : |max V 0|≤|V| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have ht : 1≤T := by dsimp only [T]; nlinarith [abs_nonneg (Real.log R),sq_nonneg |Real.log R|]
  have hr : R≤R*T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hR
  have he : holeCorrectionPatchBound α δ L d t R N=25*max V 0+P*R := by
    dsimp only [holeCorrectionPatchBound,V,P]
    ring
  rw [he]
  calc
    _ ≤ |25*max V 0|+|P*R| := abs_add_le _ _
    _ = 25*|max V 0|+|P| *R := by rw [abs_mul,abs_mul,abs_of_nonneg hR]; norm_num
    _ ≤ 25*(C*R*T)+|P| *(R*T) := add_le_add
      (mul_le_mul_of_nonneg_left (hm.trans hv) (by norm_num)) (mul_le_mul_of_nonneg_left hr (abs_nonneg P))
    _ = _ := by change _=(25*C+|P|)*R*T; ring

end Steklov.Realization.Analytic
