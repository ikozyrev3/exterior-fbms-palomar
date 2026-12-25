module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialNormBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondRadialNormBound

@[expose] public section

/-! Actual logarithmic radial kernel differentiation with the sharp scale d^-2. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_b56821a4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_logarithmicPoissonSecondRadial_le {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : (1 : ℝ)/2 ≤ Real.exp (-d))
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |logarithmicPoissonSecondRadial F d θ| ≤ (24/d^2)*‖F‖ := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hδ : 0 < 1-Real.exp (-d) := sub_pos.mpr hr1
  have hratio := exp_neg_div_one_sub_exp_neg_le_inv hd
  have hsmall : 4/d ≤ 4/d^2 := by
    apply (div_le_div_iff₀ hd (sq_pos_of_pos hd)).mpr
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  unfold logarithmicPoissonSecondRadial
  calc
    _ ≤ |Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F θ|+
        |Real.exp (-d)^2*circlePoissonSecondRadialValue (Real.exp (-d)) F θ| := abs_add_le _ _
    _ = Real.exp (-d)*|circlePoissonRadialValue (Real.exp (-d)) F θ|+
        Real.exp (-d)^2*|circlePoissonSecondRadialValue (Real.exp (-d)) F θ| := by
      rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (sq_pos_of_pos (Real.exp_pos _))]
    _ ≤ Real.exp (-d)*((4/(1-Real.exp (-d)))*‖F‖)+
        Real.exp (-d)^2*((20/(1-Real.exp (-d))^2)*‖F‖) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (abs_circlePoissonRadialValue_le_norm hr hr1 F θ) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left (abs_circlePoissonSecondRadialValue_le_norm hr hr1 F θ) (sq_nonneg _))
    _ = (4*(Real.exp (-d)/(1-Real.exp (-d)))+
        20*(Real.exp (-d)/(1-Real.exp (-d)))^2)*‖F‖ := by simp only [div_pow]; ring
    _ ≤ (4*(1/d)+20*(1/d)^2)*‖F‖ := by gcongr
    _ = (4/d+20/d^2)*‖F‖ := by simp only [div_pow]; ring
    _ ≤ (24/d^2)*‖F‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
      calc
        4/d+20/d^2 ≤ 4/d^2+20/d^2 := by linarith
        _ = 24/d^2 := by ring

theorem hasDerivAt_exp_circlePoissonRadialValue (F : C(AddCircle (2*Real.pi),ℝ))
    {d : ℝ} (hd : 0 < d) (θ : AddCircle (2*Real.pi)) :
    HasDerivAt (fun t => Real.exp (-t)*circlePoissonRadialValue (Real.exp (-t)) F θ)
      (-logarithmicPoissonSecondRadial F d θ) d := by
  have h := (hasDerivAt_logarithmicPoissonRadial F hd θ).neg
  have he : (-(fun t => logarithmicPoissonRadial F t θ)) =
      (fun t => Real.exp (-t)*circlePoissonRadialValue (Real.exp (-t)) F θ) := by
    funext t
    change -(-Real.exp (-t)*circlePoissonRadialValue (Real.exp (-t)) F θ) = _
    ring
  rw [he] at h
  exact h

end Steklov.Realization.Analytic.Holder
