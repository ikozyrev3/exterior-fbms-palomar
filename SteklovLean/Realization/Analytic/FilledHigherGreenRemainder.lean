module

public import SteklovLean.Realization.Analytic.FilledHigherGreenCoefficient

@[expose] public section

/-! Uniform n^-2 remainder in the literal direct/reflected flat leading
term of the article Green coefficient. No asymptotic identity is assumed. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem filledModeReflection_sub_one {k c d : ℝ} (hk : 1≤k)
    (hc : 1/2≤c) (hd : d≤1/2) :
    filledModeReflection k c d-1=(-4*c*k)/filledModeDenominator k c d := by
  have hn := (filledModeDenominator_pos hk hc hd).ne'
  unfold filledModeReflection
  rw [div_sub_one hn]
  unfold filledModeDenominator
  congr 1
  ring

theorem abs_filledModeReflection_sub_one_le {k c d : ℝ} (hk : 1≤k)
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) :
    |filledModeReflection k c d-1|≤4/k := by
  have hk0 : 0<k := by linarith
  have hc0 : 0≤c := by linarith
  have hn := filledModeDenominator_pos hk hc hd
  rw [filledModeReflection_sub_one hk hc hd,abs_div,abs_of_pos hn]
  have he : |-4*c*k|=4*c*k := by
    rw [show -4*c*k=-(4*c*k) by ring,abs_neg,abs_of_nonneg (by positivity)]
  rw [he]
  apply (div_le_iff₀ hn).mpr
  have h := mul_le_mul_of_nonneg_left (filledModeDenominator_lower hk hc hd) (by positivity : 0≤4/k)
  have hcancel : (4/k)*k^2=4*k := by field_simp
  rw [hcancel] at h
  exact (show 4*c*k≤4*k by nlinarith only [mul_le_mul_of_nonneg_right hc1 (show 0≤4*k by positivity)]).trans h

theorem abs_mode_product_remainder_le {k u v : ℝ} (hk : 2≤k)
    (hu : |u|≤1) (hv : |v|≤1) :
    |(k-u)*(k+v)-(k^2-1)|≤3*k := by
  have hk0 : 0≤k := by linarith
  have hku : |k*u|≤k := by
    rw [abs_mul,abs_of_nonneg hk0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hk0
  have hkv : |k*v|≤k := by
    rw [abs_mul,abs_of_nonneg hk0]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hk0
  have huv : |u*v|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have hz : |1-u*v|≤2 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [huv])
  have he : (k-u)*(k+v)-(k^2-1)=(k*v-k*u)+(1-u*v) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by
    have h := abs_sub (k*v) (k*u)
    linarith only [h,hku,hkv,hz,hk])

theorem abs_reflected_mode_product_remainder_le {k c d u v : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2)
    (hu : |u|≤1) (hv : |v|≤1) :
    |filledModeReflection k c d*(k+u)*(k+v)-(k^2-1)|≤7*k := by
  have hk0 : 0<k := by linarith
  have hD : 0≤k^2-1 := by nlinarith
  have hR := abs_filledModeReflection_le_one (show 1≤k by linarith) hc hd
  have hR1 := abs_filledModeReflection_sub_one_le (show 1≤k by linarith) hc hc1 hd
  have hB : |(k+u)*(k+v)-(k^2-1)|≤3*k := by
    simpa only [abs_neg,sub_neg_eq_add] using abs_mode_product_remainder_le hk (u := -u) (by simpa only [abs_neg] using hu) hv
  have h1 := mul_le_mul hR hB (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul_of_nonneg_right hR1 hD
  have h3 : (4/k)*(k^2-1)≤4*k := by
    have h := mul_le_mul_of_nonneg_left (show k^2-1≤k^2 by linarith) (by positivity : 0≤4/k)
    have he : (4/k)*k^2=4*k := by field_simp
    rwa [he] at h
  have he : filledModeReflection k c d*(k+u)*(k+v)-(k^2-1)=
      filledModeReflection k c d*((k+u)*(k+v)-(k^2-1))+
        (filledModeReflection k c d-1)*(k^2-1) := by ring
  rw [he]
  have htri := abs_add_le (filledModeReflection k c d*((k+u)*(k+v)-(k^2-1)))
    ((filledModeReflection k c d-1)*(k^2-1))
  simp only [abs_mul,abs_of_nonneg hD] at htri
  nlinarith only [htri,h1,h2,h3]


theorem abs_filledHigherGreen_flat_remainder {k c d : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (a t s : ℝ) :
    |filledHigherGreen k c d a t s+
      (Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))/(2*k)|≤
      (7/k^2)*(Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a))) := by
  have hk0 : 0<k := by linarith
  have hs : 0<k^2-1 := by nlinarith [sq_nonneg (k-2)]
  have hden : 0<2*k*(k^2-1) := by positivity
  let E := Real.exp (-k*|t-s|)
  let F := Real.exp (-k*(t+s-2*a))
  let A := (k-zeroField (min t s))*(k+zeroField (max t s))
  let B := (k+zeroField t)*(k+zeroField s)
  let R := filledModeReflection k c d
  have hA : |A-(k^2-1)|≤3*k :=
    abs_mode_product_remainder_le hk ((Real.abs_tanh_lt_one _).le) ((Real.abs_tanh_lt_one _).le)
  have hB : |R*B-(k^2-1)|≤7*k := by
    simpa only [B,R,mul_assoc] using!
      abs_reflected_mode_product_remainder_le hk hc hc1 hd ((Real.abs_tanh_lt_one t).le) ((Real.abs_tanh_lt_one s).le)
  have hE : 0≤E := (Real.exp_pos _).le
  have hF : 0≤F := (Real.exp_pos _).le
  have hnum : |E*(A-(k^2-1))+F*(R*B-(k^2-1))|≤7*k*(E+F) := by
    have htri := abs_add_le (E*(A-(k^2-1))) (F*(R*B-(k^2-1)))
    rw [abs_mul,abs_mul,abs_of_nonneg hE,abs_of_nonneg hF] at htri
    have hmA := mul_le_mul_of_nonneg_left hA hE
    have hmB := mul_le_mul_of_nonneg_left hB hF
    have hn : 0≤k*E := mul_nonneg hk0.le hE
    nlinarith only [htri,hmA,hmB,hn]
  have hpoly : k^2≤2*(k^2-1) := by nlinarith [sq_nonneg (k-2)]
  have hcoef : 7*k≤(7/k^2)*(2*k*(k^2-1)) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hk0)).mpr
    have hm := mul_le_mul_of_nonneg_left hpoly (by positivity : 0≤7*k)
    nlinarith only [hm]
  have heq : filledHigherGreen k c d a t s+(E+F)/(2*k)=
      -(E*(A-(k^2-1))+F*(R*B-(k^2-1)))/(2*k*(k^2-1)) := by
    unfold filledHigherGreen
    dsimp only [A,B,R,E,F]
    field_simp [hk0.ne',hs.ne'] <;> ring
  change |filledHigherGreen k c d a t s+(E+F)/(2*k)|≤(7/k^2)*(E+F)
  rw [heq,abs_div,abs_neg,abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  apply hnum.trans
  have hm := mul_le_mul_of_nonneg_right hcoef (add_nonneg hE hF)
  convert hm using 1 <;> ring

end Steklov.Realization.Analytic
