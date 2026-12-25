module

public import SteklovLean.Realization.Analytic.Holder.CircleLogPoissonSecondNormBound

@[expose] public section

/-! A genuine radial kernel-shift estimate with no derivatives of the angular profile. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_e4679da7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_exp_circlePoissonRadialValue_sub_le {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) (hbr : (1 : ℝ)/2 ≤ Real.exp (-b))
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |Real.exp (-b)*circlePoissonRadialValue (Real.exp (-b)) F θ-
      Real.exp (-a)*circlePoissonRadialValue (Real.exp (-a)) F θ| ≤
      ((24/a^2)*‖F‖)*(b-a) := by
  have hf (x : ℝ) (hx : x ∈ Icc a b) :=
    (hasDerivAt_exp_circlePoissonRadialValue F (ha.trans_le hx.1) θ).hasDerivWithinAt (s := Icc a b)
  have hb (x : ℝ) (hx : x ∈ Ico a b) :
      ‖-logarithmicPoissonSecondRadial F x θ‖ ≤ (24/a^2)*‖F‖ := by
    rw [norm_neg,Real.norm_eq_abs]
    have hx0 : 0 < x := ha.trans_le hx.1
    have hr : (1 : ℝ)/2 ≤ Real.exp (-x) :=
      hbr.trans (Real.exp_le_exp.mpr (neg_le_neg hx.2.le))
    apply (abs_logarithmicPoissonSecondRadial_le hx0 (hx.2.le.trans hb1) hr F θ).trans
    have hratio : (24 : ℝ)/x^2 ≤ 24/a^2 := by gcongr; exact hx.1
    exact mul_le_mul_of_nonneg_right hratio (norm_nonneg F)
  simpa only [Real.norm_eq_abs] using!
    norm_image_sub_le_of_norm_deriv_le_segment' hf hb b (right_mem_Icc.mpr hab)

end Steklov.Realization.Analytic.Holder
