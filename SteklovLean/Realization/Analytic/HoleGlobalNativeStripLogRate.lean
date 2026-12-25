module

public import SteklovLean.Realization.Analytic.HoleGlobalCorrectionLogRate
public import SteklovLean.Realization.Analytic.HoleGlobalNativeStripPatchBound

@[expose] public section

/-! Explicit logarithmic radius rate of the actual global native correction
patch coefficient, retaining all d,delta,height and truncation factors. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def holeGlobalNativeStripLogRateConstant (α : ℝ≥0) (δ L d t b N : ℝ) : ℝ :=
  25*holeGlobalCorrectionLogRateConstant α d t (t+(|filledDoublingA d-t|+|b+1-t|)) N+
    |65*(8*filledOmegaC2JetBound*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41))*
      holeResidualSharpCompactConstant α*N|

theorem holeGlobalNativeStripLogRateConstant_nonneg (α : ℝ≥0) (δ L d t b N : ℝ) :
    0≤holeGlobalNativeStripLogRateConstant α δ L d t b N :=
  add_nonneg (mul_nonneg (by norm_num) (holeGlobalCorrectionLogRateConstant_nonneg _ _ _ _ _)) (abs_nonneg _)

theorem abs_holeGlobalNativeStripPatchBound_le_log_rate (α : ℝ≥0) (δ L d t b R N : ℝ)
    (hR : 0≤R) :
    |holeGlobalNativeStripPatchBound α δ L d t b R N|≤
      holeGlobalNativeStripLogRateConstant α δ L d t b N*R*(1+|Real.log R|)^2 := by
  let u := t+(|filledDoublingA d-t|+|b+1-t|)
  let V := holeGlobalCorrectionValueBound α d t u R N
  let C := holeGlobalCorrectionLogRateConstant α d t u N
  let P := 65*(8*filledOmegaC2JetBound*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41))*
    holeResidualSharpCompactConstant α*N
  let T := (1+|Real.log R|)^2
  have hv : |V|≤C*R*T := abs_holeGlobalCorrectionValueBound_le_log_rate α d t u R N hR
  have hm : |max V 0|≤|V| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have ht : 1≤T := by dsimp only [T]; nlinarith [abs_nonneg (Real.log R),sq_nonneg |Real.log R|]
  have hr : R≤R*T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hR
  have he : holeGlobalNativeStripPatchBound α δ L d t b R N=25*max V 0+P*R := by
    dsimp only [holeGlobalNativeStripPatchBound,V,u,P]
    ring
  rw [he]
  calc
    _ ≤ |25*max V 0|+|P*R| := abs_add_le _ _
    _ = 25*|max V 0|+|P| *R := by rw [abs_mul,abs_mul,abs_of_nonneg hR]; norm_num
    _ ≤ 25*(C*R*T)+|P| *(R*T) := add_le_add
      (mul_le_mul_of_nonneg_left (hm.trans hv) (by norm_num)) (mul_le_mul_of_nonneg_left hr (abs_nonneg P))
    _ = _ := by change _=(25*C+|P|)*R*T; ring

end Steklov.Realization.Analytic
