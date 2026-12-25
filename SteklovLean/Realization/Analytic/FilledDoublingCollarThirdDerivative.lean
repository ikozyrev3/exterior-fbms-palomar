module

public import SteklovLean.Realization.Analytic.FilledDoublingCollarCoefficientBounds

@[expose] public section

/-! Third log-radius derivative needed for a genuine joint Holder potential coefficient. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledDoublingRadiusSqThird (d t : ℝ) : ℝ :=
  8*(filledDoublingWaist d)^2*Real.cosh t*Real.sinh t

def filledDoublingLogRadiusThird (d t : ℝ) : ℝ :=
  filledDoublingRadiusSqThird d t/(2*filledDoublingRadiusSq d t)-
    3*filledDoublingRadiusSqFirst d t*filledDoublingRadiusSqSecond d t/(2*(filledDoublingRadiusSq d t)^2)+
    (filledDoublingRadiusSqFirst d t)^3/(filledDoublingRadiusSq d t)^3

theorem filledDoublingRadiusSqSecond_hasDerivAt (d t : ℝ) :
    HasDerivAt (filledDoublingRadiusSqSecond d) (filledDoublingRadiusSqThird d t) t := by
  have he : filledDoublingRadiusSqSecond d=(fun x => 4*(filledDoublingWaist d*Real.cosh x)^2) :=
    funext (fun x => filledDoublingRadiusSqSecond_eq_scale d x)
  rw [he]
  exact ((((Real.hasDerivAt_cosh t).const_mul (filledDoublingWaist d)).pow 2).const_mul 4).congr_deriv (by
    unfold filledDoublingRadiusSqThird
    norm_num
    ring)

theorem filledDoublingLogRadiusSecond_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledDoublingLogRadiusSecond d) (filledDoublingLogRadiusThird d t) t := by
  have hs := (filledDoublingRadiusSq_pos hd0 hd t).ne'
  have h0 := filledDoublingRadiusSq_hasDerivAt d t
  have h1 := filledDoublingRadiusSqFirst_hasDerivAt d t
  have h2 := filledDoublingRadiusSqSecond_hasDerivAt d t
  have hA := h2.div (h0.const_mul 2) (mul_ne_zero (by norm_num) hs)
  have hB := (h1.pow 2).div ((h0.pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hs))
  exact (hA.sub hB).congr_deriv (by
    unfold filledDoublingLogRadiusThird
    simp only [Pi.pow_apply]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one]
    field_simp [hs]
    <;> ring)

theorem abs_filledDoublingRadiusSqThird_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    |filledDoublingRadiusSqThird d t|≤8*filledDoublingRadiusSq d t := by
  have hsinh : |Real.sinh t|≤Real.cosh t := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos t).le).mp
    rw [sq_abs]
    nlinarith only [Real.cosh_sq_sub_sinh_sq t]
  have h := mul_le_mul_of_nonneg_left hsinh
    (show 0≤8*(filledDoublingWaist d)^2*Real.cosh t by positivity)
  rw [filledDoublingRadiusSqThird,abs_mul,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ)<8),abs_of_nonneg (sq_nonneg _),abs_of_pos (Real.cosh_pos t)]
  unfold filledDoublingRadiusSq
  change _≤8*((filledDoublingWaist d*Real.cosh t)^2+(filledDoublingHeight d t)^2)
  nlinarith only [h,sq_nonneg (filledDoublingHeight d t)]

theorem abs_filledDoublingLogRadiusThird_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    |filledDoublingLogRadiusThird d t|≤24 := by
  have hs := filledDoublingRadiusSq_pos hd0 hd t
  have h1 := abs_filledDoublingRadiusSqFirst_le hd0 hd t
  have h2 : 0≤filledDoublingRadiusSqSecond d t := by rw [filledDoublingRadiusSqSecond_eq_scale]; positivity
  have h2b : filledDoublingRadiusSqSecond d t≤4*filledDoublingRadiusSq d t := by
    rw [filledDoublingRadiusSqSecond_eq_scale]
    unfold filledDoublingRadiusSq
    nlinarith only [sq_nonneg (filledDoublingHeight d t)]
  have hA : |filledDoublingRadiusSqThird d t/(2*filledDoublingRadiusSq d t)|≤4 := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*filledDoublingRadiusSq d t)]
    apply (div_le_iff₀ (by positivity : 0<2*filledDoublingRadiusSq d t)).mpr
    nlinarith only [abs_filledDoublingRadiusSqThird_le hd0 hd t]
  have hB : |3*filledDoublingRadiusSqFirst d t*filledDoublingRadiusSqSecond d t/(2*(filledDoublingRadiusSq d t)^2)|≤12 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<3),abs_of_nonneg h2,
      abs_of_pos (by positivity : 0<2*(filledDoublingRadiusSq d t)^2)]
    apply (div_le_iff₀ (by positivity : 0<2*(filledDoublingRadiusSq d t)^2)).mpr
    have hm := mul_le_mul h1 h2b h2 (by positivity : 0≤2*filledDoublingRadiusSq d t)
    nlinarith only [hm]
  have hC : |(filledDoublingRadiusSqFirst d t)^3/(filledDoublingRadiusSq d t)^3|≤8 := by
    rw [abs_div,abs_pow,abs_of_pos (pow_pos hs 3)]
    apply (div_le_iff₀ (pow_pos hs 3)).mpr
    have hp := pow_le_pow_left₀ (abs_nonneg _) h1 3
    nlinarith only [hp]
  unfold filledDoublingLogRadiusThird
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  linarith only [hA,hB,hC]

end Steklov.Realization.Analytic
