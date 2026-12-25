module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalDriftBound
public import SteklovLean.Realization.Analytic.QuotientPeriodizedNativeMass

@[expose] public section

/-! Explicit uniform first-order bounds for the actual forcing multiplier. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledPeriodizedForcingWeight (d δ t : ℝ) : ℝ :=
  Real.exp (δ*t)*filledNativeToCylinderFactor d t

theorem hasDerivAt_filledDoublingScale (d t : ℝ) :
    HasDerivAt (filledDoublingScale d) (filledDoublingScale d t*Real.tanh t) t := by
  have h := (Real.hasDerivAt_cosh t).const_mul
    (filledDoublingC d*Real.sqrt (1-(filledDoublingC d)^2))
  apply h.congr_deriv
  unfold filledDoublingScale
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']

theorem hasDerivAt_filledPeriodizedForcingWeight {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (δ t : ℝ) :
    HasDerivAt (filledPeriodizedForcingWeight d δ)
      (filledPeriodizedForcingWeight d δ t*
        (δ+2*Real.tanh t+deriv (filledDoublingGlobalLogWeight d) t)) t := by
  have hscale := hasDerivAt_filledDoublingScale d t
  have hψ := ((contDiff_filledDoublingGlobalLogWeight hd0 hd).differentiable (by simp)).differentiableAt.hasDerivAt (x:=t)
  have he := ((hasDerivAt_id t).const_mul δ).exp
  have h := (he.mul (hscale.pow 2)).mul hψ.exp
  change HasDerivAt (fun s => Real.exp (δ*s)*(filledDoublingScale d s)^2*
    Real.exp (filledDoublingGlobalLogWeight d s)) _ t at h
  have heq : (fun s => Real.exp (δ*s)*(filledDoublingScale d s)^2*
      Real.exp (filledDoublingGlobalLogWeight d s))=filledPeriodizedForcingWeight d δ := by
    funext s
    unfold filledPeriodizedForcingWeight filledNativeToCylinderFactor
    ring
  rw [heq] at h
  apply h.congr_deriv
  unfold filledPeriodizedForcingWeight filledNativeToCylinderFactor
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

theorem abs_deriv_filledPeriodizedForcingWeight_le {d δ t : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (ht : filledDoublingA d≤t) :
    |deriv (filledPeriodizedForcingWeight d δ) t|≤
      (|δ|+2+articleOmegaLogProfileBound 1)*filledPeriodizedForcingWeight d δ t := by
  rw [(hasDerivAt_filledPeriodizedForcingWeight hd0 hd δ t).deriv,abs_mul]
  have hw : 0≤filledPeriodizedForcingWeight d δ t := by
    unfold filledPeriodizedForcingWeight filledNativeToCylinderFactor
    positivity
  rw [abs_of_nonneg hw]
  have hψ := abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht
  have htan : |Real.tanh t|≤1 := le_of_lt (Real.abs_tanh_lt_one t)
  have hb : |δ+2*Real.tanh t+deriv (filledDoublingGlobalLogWeight d) t|≤
      |δ|+2+articleOmegaLogProfileBound 1 := by
    have h1 := abs_add_le (δ+2*Real.tanh t) (deriv (filledDoublingGlobalLogWeight d) t)
    have h2 := abs_add_le δ (2*Real.tanh t)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)] at h2
    linarith
  exact (mul_le_mul_of_nonneg_left hb hw).trans_eq (by ring)

theorem filledPeriodizedForcingWeight_le_exp {d δ t u : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (hδ : 0≤δ)
    (ht : filledDoublingA d≤t) (htu : t≤u) :
    filledPeriodizedForcingWeight d δ t≤3*Real.exp ((δ+2)*u) := by
  have hk := filledDoublingScale_pos hd0 hd ht
  have hs := filledDoublingScale_le_exp hd0 hd ht
  have hb := (filledNativeToCylinderFactor_bounds hd0 hd ht).2
  have hsq : (filledDoublingScale d t)^2≤(Real.exp t)^2 := by nlinarith [Real.exp_pos t]
  have he : Real.exp (δ*t)*((Real.exp t)^2)=Real.exp ((δ+2)*t) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (δ*t)*(3*(filledDoublingScale d t)^2) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ Real.exp (δ*t)*(3*(Real.exp t)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Real.exp_pos _).le
    _ = 3*Real.exp ((δ+2)*t) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left htu (by linarith : 0≤δ+2))) (by norm_num)

end Steklov.Realization.Analytic
