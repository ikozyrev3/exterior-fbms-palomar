module

public import SteklovLean.Realization.Analytic.FilledDoublingOrthonormalFrame

@[expose] public section

/-! Actual reciprocal physical conformal metric ratio and its local estimates. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set

def filledDoublingCentreInverseMetricProfile (d t0 t : ℝ) : ℝ :=
  (filledDoublingScale d t0)^2/(filledDoublingScale d t)^2

theorem filledDoublingCentreInverseMetricProfile_pos {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t0 t : ℝ) :
    0<filledDoublingCentreInverseMetricProfile d t0 t :=
  div_pos (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd t0)) (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd t))

theorem filledDoublingCentreInverseMetricProfile_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t0 t : ℝ) :
    HasDerivAt (filledDoublingCentreInverseMetricProfile d t0)
      (-2*zeroField t*filledDoublingCentreInverseMetricProfile d t0 t) t := by
  have hs := (filledDoublingScale_pos_all hd0 hd t).ne'
  have hc := (Real.hasDerivAt_cosh t).const_mul (filledDoublingWaist d)
  have h := (hasDerivAt_const t ((filledDoublingScale d t0)^2)).div (hc.pow 2) (pow_ne_zero 2 hs)
  exact h.congr_deriv (by
    simp only [Pi.pow_apply]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one]
    unfold filledDoublingCentreInverseMetricProfile zeroField
    rw [Real.tanh_eq_sinh_div_cosh]
    change (0*(filledDoublingWaist d*Real.cosh t)^2-(filledDoublingScale d t0)^2*
      (2*(filledDoublingWaist d*Real.cosh t)*(filledDoublingWaist d*Real.sinh t)))/
      ((filledDoublingWaist d*Real.cosh t)^2)^2=
      -2*(Real.sinh t/Real.cosh t)*((filledDoublingScale d t0)^2/(filledDoublingWaist d*Real.cosh t)^2)
    generalize hw : filledDoublingWaist d=w
    have hw0 : w≠0 := by rw [← hw]; exact (filledDoublingWaist_pos hd0 hd).ne'
    generalize hN : filledDoublingScale d t0=N
    field_simp [hw0,(Real.cosh_pos t).ne']
    <;> ring)

theorem filledDoublingCentreInverseMetricProfile_le {d t0 t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : |t-t0|≤4) : filledDoublingCentreInverseMetricProfile d t0 t≤Real.exp 8 := by
  have h := (filledDoubling_metric_patch_comparison hd0 hd ht).2
  unfold filledDoublingCentreInverseMetricProfile
  apply (div_le_iff₀ (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd t))).mpr
  simpa only [show (2:ℝ)*4=8 by norm_num] using h

theorem abs_filledDoublingCentreInverseMetricProfile_deriv_le {d t0 t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : |t-t0|≤4) :
    |(-2)*zeroField t*filledDoublingCentreInverseMetricProfile d t0 t|≤2*Real.exp 8 := by
  rw [abs_mul,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0),
    abs_of_pos (filledDoublingCentreInverseMetricProfile_pos hd0 hd t0 t)]
  have h := mul_le_mul (abs_zeroField_le t) (filledDoublingCentreInverseMetricProfile_le hd0 hd ht)
    (filledDoublingCentreInverseMetricProfile_pos hd0 hd t0 t).le (by norm_num : (0:ℝ)≤1)
  nlinarith only [h]

theorem filledDoublingCentreInverseMetricProfile_lipschitz {d t0 x y : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hx : x∈Icc (t0-4) (t0+4)) (hy : y∈Icc (t0-4) (t0+4)) :
    |filledDoublingCentreInverseMetricProfile d t0 x-filledDoublingCentreInverseMetricProfile d t0 y|≤
      (2*Real.exp 8)*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t∈Icc (t0-4) (t0+4)) => (filledDoublingCentreInverseMetricProfile_hasDerivAt hd0 hd t0 t).hasDerivWithinAt)
    (fun t ht => (show ‖(-2)*zeroField t*filledDoublingCentreInverseMetricProfile d t0 t‖≤2*Real.exp 8 by
      rw [Real.norm_eq_abs]
      exact abs_filledDoublingCentreInverseMetricProfile_deriv_le hd0 hd (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2])))
    (convex_Icc (t0-4) (t0+4)) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem filledDoublingCentreInverseMetricProfile_cancel {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t0 t : ℝ) :
    filledDoublingCentreInverseMetricProfile d t0 t*(filledDoublingScale d t/filledDoublingScale d t0)^2=1 := by
  unfold filledDoublingCentreInverseMetricProfile
  field_simp [(filledDoublingScale_pos_all hd0 hd t0).ne',(filledDoublingScale_pos_all hd0 hd t).ne']

end Steklov.Realization.Analytic
