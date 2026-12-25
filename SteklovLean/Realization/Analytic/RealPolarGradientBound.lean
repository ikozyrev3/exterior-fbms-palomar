module

public import SteklovLean.Realization.Analytic.RealPolarHessianRotation

@[expose] public section

/-! Quantitative control of the full actual Cartesian differential from
its radial and unit polar angular components, in the product max norm. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem realPlaneLinear_opNorm_le_polar (D : (ℝ×ℝ) →L[ℝ] ℝ) (θ : ℝ)
    {A B : ℝ} (hA : ‖D (realPolarRadial θ)‖≤A) (hB : ‖D (realPolarAngular 1 θ)‖≤B) :
    ‖D‖≤2*(A+B) := by
  have ha : 0≤A := (norm_nonneg _).trans hA
  have hb : 0≤B := (norm_nonneg _).trans hB
  have hc : ‖Real.cos θ‖≤1 := by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one θ
  have hs : ‖Real.sin θ‖≤1 := by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one θ
  have haxis1 : ‖D (1,0)‖≤A+B := by
    rw [realPolar_first_axis θ,map_add,map_smul,map_smul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_smul _ _).le.trans ((mul_le_mul hc hA (norm_nonneg _) (by norm_num)).trans_eq (one_mul A)))
      ((norm_smul _ _).le.trans ((mul_le_mul (by simpa only [norm_neg] using hs) hB
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul B))))
  have haxis2 : ‖D (0,1)‖≤A+B := by
    rw [realPolar_second_axis θ,map_add,map_smul,map_smul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_smul _ _).le.trans ((mul_le_mul hs hA (norm_nonneg _) (by norm_num)).trans_eq (one_mul A)))
      ((norm_smul _ _).le.trans ((mul_le_mul hc hB (norm_nonneg _) (by norm_num)).trans_eq (one_mul B))))
  apply D.opNorm_le_bound (by positivity)
  intro v
  rw [realPlaneLinear_expand]
  calc
    _ ≤ ‖v.1‖*‖D (1,0)‖+‖v.2‖*‖D (0,1)‖ := by
      simpa only [norm_mul] using norm_add_le (v.1*D (1,0)) (v.2*D (0,1))
    _ ≤ ‖v‖*(A+B)+‖v‖*(A+B) := add_le_add
      (mul_le_mul (norm_fst_le v) haxis1 (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le v) haxis2 (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end Steklov.Realization.Analytic
