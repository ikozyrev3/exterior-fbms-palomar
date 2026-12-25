module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalThirdDerivative

@[expose] public section

/-! Actual derivative and uniform Lipschitz-size bound of the global potential. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingGlobalPotential_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledDoublingGlobalPotential d)
      (deriv (deriv (deriv (filledDoublingGlobalLogWeight d))) t+
        2*deriv (filledDoublingGlobalLogWeight d) t*deriv (deriv (filledDoublingGlobalLogWeight d)) t-
        4*zeroField t*neckPotential t) t := by
  have h2 := filledDoublingGlobalLogWeight_deriv_hasDerivAt hd0 hd t
  have h2' := h2.congr_deriv h2.deriv.symm
  have h3 := filledDoublingGlobalLogWeight_second_hasDerivAt hd0 hd t
  have h3' := h3.congr_deriv h3.deriv.symm
  have h := (h3'.add (h2'.pow 2)).add ((hasDerivAt_neckPotential t).const_mul 2)
  exact h.congr_deriv (by ring)

theorem abs_deriv_filledDoublingGlobalPotential_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |deriv (filledDoublingGlobalPotential d) t|≤
      articleOmegaLogProfileBound 3+6*articleOmegaLogProfileBound 2+24*articleOmegaLogProfileBound 1+
      2*articleOmegaLogProfileBound 1*(articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1)+4 := by
  have hA := abs_third_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht
  have hB : |2*deriv (filledDoublingGlobalLogWeight d) t*deriv (deriv (filledDoublingGlobalLogWeight d)) t|≤
      2*articleOmegaLogProfileBound 1*(articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht)
      (abs_second_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht) (abs_nonneg _)
      (articleOmegaLogProfileBound_nonneg 1)
    nlinarith only [h]
  have hC : |4*zeroField t*neckPotential t|≤4 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have h := mul_le_mul (abs_zeroField_le t) (abs_neckPotential_le t) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith only [h]
  rw [(filledDoublingGlobalPotential_hasDerivAt hd0 hd t).deriv]
  exact (abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hC)

end Steklov.Realization.Analytic
