module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalSecondDerivative

@[expose] public section

/-! Parameter-uniform potential bound for the actual global article operator. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem abs_filledDoublingGlobalPotential_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |filledDoublingGlobalPotential d t|≤articleOmegaLogProfileBound 2+
      2*articleOmegaLogProfileBound 1+(articleOmegaLogProfileBound 1)^2+2 := by
  have h1 := abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht
  have h2 := abs_second_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht
  have hs : |(deriv (filledDoublingGlobalLogWeight d) t)^2|≤(articleOmegaLogProfileBound 1)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hq : |2*neckPotential t|≤2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul_of_nonneg_left (abs_neckPotential_le t) (by norm_num : (0:ℝ)≤2)
    simpa only [mul_one] using h
  unfold filledDoublingGlobalPotential
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h2 hs)) hq)

end Steklov.Realization.Analytic
