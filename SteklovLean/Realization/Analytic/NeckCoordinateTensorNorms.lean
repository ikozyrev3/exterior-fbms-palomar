module

public import SteklovLean.Realization.Analytic.NeckContinuousPartials

@[expose] public section

/-! Exact coordinate readings and uniform operator norm comparisons for
actual linear and symmetric bilinear forms on the physical coordinate plane. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem norm_realCoordinateDifferential_le (a b : ℝ) :
    ‖realCoordinateDifferential a b‖≤|a|+|b| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change |a*x.1+b*x.2|≤_
  calc
    _ ≤ |a*x.1|+|b*x.2| := abs_add_le _ _
    _ = |a| *|x.1|+|b| *|x.2| := by rw [abs_mul,abs_mul]
    _ ≤ |a| *‖x‖+|b| *‖x‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg a))
      (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg b))
    _ = _ := by ring

theorem abs_fst_le_norm_realCoordinateDifferential (a b : ℝ) :
    |a|≤‖realCoordinateDifferential a b‖ := by
  have h := (realCoordinateDifferential a b).le_opNorm ((1 : ℝ),(0 : ℝ))
  have he : realCoordinateDifferential a b (1,0)=a := by change a*1+b*0=a; ring
  have hx : ‖((1 : ℝ),(0 : ℝ))‖=1 := by norm_num [Prod.norm_def]
  rw [he,hx,mul_one,Real.norm_eq_abs] at h
  exact h

theorem abs_snd_le_norm_realCoordinateDifferential (a b : ℝ) :
    |b|≤‖realCoordinateDifferential a b‖ := by
  have h := (realCoordinateDifferential a b).le_opNorm ((0 : ℝ),(1 : ℝ))
  have he : realCoordinateDifferential a b (0,1)=b := by change a*0+b*1=b; ring
  have hx : ‖((0 : ℝ),(1 : ℝ))‖=1 := by norm_num [Prod.norm_def]
  rw [he,hx,mul_one,Real.norm_eq_abs] at h
  exact h

def realCoordinateHessian (a b c : ℝ) : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (realCoordinateDifferential a b)+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (realCoordinateDifferential b c)

theorem realCoordinateHessian_apply (a b c : ℝ) (x y : ℝ × ℝ) :
    realCoordinateHessian a b c x y=a*x.1*y.1+b*(x.1*y.2+x.2*y.1)+c*x.2*y.2 := by
  change x.1*(a*y.1+b*y.2)+x.2*(b*y.1+c*y.2)=_
  ring

theorem norm_realCoordinateHessian_le (a b c : ℝ) :
    ‖realCoordinateHessian a b c‖≤|a|+2*|b|+|c| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖x.1 • realCoordinateDifferential a b+x.2 • realCoordinateDifferential b c‖≤_
  calc
    _ ≤ ‖x.1 • realCoordinateDifferential a b‖+‖x.2 • realCoordinateDifferential b c‖ := norm_add_le _ _
    _ = |x.1| *‖realCoordinateDifferential a b‖+|x.2| *‖realCoordinateDifferential b c‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ |x.1| *(|a|+|b|)+|x.2| *(|b|+|c|) := add_le_add
      (mul_le_mul_of_nonneg_left (norm_realCoordinateDifferential_le a b) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_realCoordinateDifferential_le b c) (abs_nonneg _))
    _ ≤ ‖x‖*(|a|+|b|)+‖x‖*(|b|+|c|) := add_le_add
      (mul_le_mul_of_nonneg_right (norm_fst_le x) (by positivity))
      (mul_le_mul_of_nonneg_right (norm_snd_le x) (by positivity))
    _ = _ := by ring

theorem abs_radial_le_norm_realCoordinateHessian (a b c : ℝ) : |a|≤‖realCoordinateHessian a b c‖ := by
  have h := le_trans ((realCoordinateHessian a b c (1,0)).le_opNorm (1,0))
    (mul_le_mul_of_nonneg_right ((realCoordinateHessian a b c).le_opNorm (1,0)) (norm_nonneg _))
  have hx : ‖((1 : ℝ),(0 : ℝ))‖=1 := by norm_num [Prod.norm_def]
  rw [realCoordinateHessian_apply,hx,mul_one,mul_one] at h
  simpa only [mul_one,mul_zero,zero_add,add_zero,Real.norm_eq_abs] using h

theorem abs_mixed_le_norm_realCoordinateHessian (a b c : ℝ) : |b|≤‖realCoordinateHessian a b c‖ := by
  have h := le_trans ((realCoordinateHessian a b c (1,0)).le_opNorm (0,1))
    (mul_le_mul_of_nonneg_right ((realCoordinateHessian a b c).le_opNorm (1,0)) (norm_nonneg _))
  have hx : ‖((1 : ℝ),(0 : ℝ))‖=1 := by norm_num [Prod.norm_def]
  have hy : ‖((0 : ℝ),(1 : ℝ))‖=1 := by norm_num [Prod.norm_def]
  rw [realCoordinateHessian_apply,hx,hy,mul_one,mul_one] at h
  simpa only [mul_one,mul_zero,zero_add,add_zero,Real.norm_eq_abs] using h

theorem abs_angular_le_norm_realCoordinateHessian (a b c : ℝ) : |c|≤‖realCoordinateHessian a b c‖ := by
  have h := le_trans ((realCoordinateHessian a b c (0,1)).le_opNorm (0,1))
    (mul_le_mul_of_nonneg_right ((realCoordinateHessian a b c).le_opNorm (0,1)) (norm_nonneg _))
  have hx : ‖((0 : ℝ),(1 : ℝ))‖=1 := by norm_num [Prod.norm_def]
  rw [realCoordinateHessian_apply,hx,mul_one,mul_one] at h
  simpa only [mul_one,mul_zero,zero_add,add_zero,Real.norm_eq_abs] using h

end Steklov.Realization.Analytic.Neck
