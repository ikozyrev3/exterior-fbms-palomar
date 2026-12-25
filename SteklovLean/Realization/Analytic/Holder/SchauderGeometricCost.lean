module

public import SteklovLean.Realization.Analytic.Holder.SchauderIterationScales

@[expose] public section

/-! Explicit geometric majorization of the actual cutoff forcing costs. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem schauder_geometric_forcing_bound {D B P A G s b : ℝ}
    (hD : 0≤D) (hB : 0≤B) (hP : 0≤P) (hA : 0≤A) (hG : 0≤G)
    (hs : 0<s) (hb : 0<b) (hb1 : b≤1) (n : ℕ) :
    D*((2048*B*(8 : ℝ)^n)*P+(1+122880*B*(8 : ℝ)^n/(s*b^n)^2)*A+G)≤
      (D*(2048*B+2+122880*B/s^2)*(P+A+G))*(8/b^2)^n := by
  have hbsq : b^2≤1 := by nlinarith only [hb,hb1,mul_nonneg hb.le (sub_nonneg.mpr hb1)]
  have hH8 : 8≤8/b^2 := (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by nlinarith only [hbsq])
  have hH1 : 1≤8/b^2 := le_trans (by norm_num) hH8
  have h8pow : (8 : ℝ)^n≤(8/b^2)^n := pow_le_pow_left₀ (by norm_num) hH8 n
  have h1pow : 1≤(8/b^2)^n := one_le_pow₀ hH1
  have hscale := schauder_geometric_forcing_coefficient s b n
  have hcost : 122880*B*(8 : ℝ)^n/(s*b^n)^2=(122880*B/s^2)*(8/b^2)^n := by
    calc
      _ = (122880*B)*((8 : ℝ)^n/(s*b^n)^2) := by ring
      _ = _ := by rw [hscale]; ring
  have hP' := mul_le_mul_of_nonneg_left h8pow (show 0≤D*2048*B*P by positivity)
  have hA' := mul_le_mul_of_nonneg_left h1pow (mul_nonneg hD hA)
  have hG' := mul_le_mul_of_nonneg_left h1pow (mul_nonneg hD hG)
  have hL : 0≤122880*B/s^2 := by positivity
  have hmajor : 2048*B*P+(1+122880*B/s^2)*A+G≤
      (2048*B+2+122880*B/s^2)*(P+A+G) := by
    nlinarith only [hP,hA,hG,mul_nonneg hB hA,mul_nonneg hB hG,
      mul_nonneg hL hP,mul_nonneg hL hG]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmajor hD)
    (pow_nonneg (by positivity : 0≤8/b^2) n)
  rw [hcost]
  nlinarith only [hP',hA',hG',hm]

end Steklov.Realization.Analytic.Holder
