module

public import SteklovLean.Realization.Analytic.HoleGlobalCorrectionValueBound

@[expose] public section

/-! EXACT quadratic logarithmic profile of the actual global correction
coefficient, and an explicit R(1+|log R|)^2 majorant. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem abs_quadratic_log_profile_le {R y : ℝ} (hR : 0≤R) (hy : 0≤y) (a b c : ℝ) :
    |a*R+b*(R*y)+c*(R*y^2)|≤(|a|+|b|+|c|)*R*(1+y)^2 := by
  let T := (1+y)^2
  have h1 : 1≤T := by dsimp only [T]; nlinarith only [hy,sq_nonneg y]
  have h2 : y≤T := by dsimp only [T]; nlinarith only [hy,sq_nonneg y]
  have h3 : y^2≤T := by dsimp only [T]; nlinarith only [hy]
  have hr1 : R≤R*T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hR
  have hr2 := mul_le_mul_of_nonneg_left h2 hR
  have hr3 := mul_le_mul_of_nonneg_left h3 hR
  calc
    _ ≤ |a*R|+|b*(R*y)|+|c*(R*y^2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a| *R+|b| *(R*y)+|c| *(R*y^2) := by
      simp only [abs_mul,abs_of_nonneg hR,abs_of_nonneg hy,abs_of_nonneg (sq_nonneg y)]
    _ ≤ |a| *(R*T)+|b| *(R*T)+|c| *(R*T) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr1 (abs_nonneg a))
        (mul_le_mul_of_nonneg_left hr2 (abs_nonneg b))) (mul_le_mul_of_nonneg_left hr3 (abs_nonneg c))
    _ = _ := by dsimp only [T]; ring

def holeGlobalCorrectionLogCoefficients (α : ℝ≥0) (d t u N : ℝ) : ℝ×ℝ×ℝ :=
  let A := Real.pi*holeResidualSharpCompactConstant α*N
  let W := 4*Real.pi*holeGlobalMetricResidualConstant α*N
  let m0 := A+2*W
  let m1 := W/Real.log 2
  let k := filledDoublingScale d t
  let K := filledGreenStripMassCoefficient d (t+8)+6+
    6*Real.log (k*(|u-t|+Real.pi)+2*Real.pi*k+2)+2*(|Real.log k|+Real.log 2)
  let Q := 12*Real.exp 8/(2*Real.pi)
  (Q*(18*A+K*m0),Q*(6*A+K*m1+6*m0),Q*6*m1)

theorem holeGlobalCorrectionValueBound_quadratic_log (α : ℝ≥0) (d t u R N : ℝ) :
    let p := holeGlobalCorrectionLogCoefficients α d t u N
    holeGlobalCorrectionValueBound α d t u R N=
      p.1*R+p.2.1*(R*|Real.log R|)+p.2.2*(R*|Real.log R|^2) := by
  unfold holeGlobalCorrectionLogCoefficients holeGlobalCorrectionValueBound
  ring

def holeGlobalCorrectionLogRateConstant (α : ℝ≥0) (d t u N : ℝ) : ℝ :=
  let p := holeGlobalCorrectionLogCoefficients α d t u N
  |p.1|+|p.2.1|+|p.2.2|

theorem holeGlobalCorrectionLogRateConstant_nonneg (α : ℝ≥0) (d t u N : ℝ) :
    0≤holeGlobalCorrectionLogRateConstant α d t u N := by
  exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem abs_holeGlobalCorrectionValueBound_le_log_rate (α : ℝ≥0) (d t u R N : ℝ) (hR : 0≤R) :
    |holeGlobalCorrectionValueBound α d t u R N|≤
      holeGlobalCorrectionLogRateConstant α d t u N*R*(1+|Real.log R|)^2 := by
  rw [holeGlobalCorrectionValueBound_quadratic_log]
  exact abs_quadratic_log_profile_le hR (abs_nonneg _) _ _ _

end Steklov.Realization.Analytic
