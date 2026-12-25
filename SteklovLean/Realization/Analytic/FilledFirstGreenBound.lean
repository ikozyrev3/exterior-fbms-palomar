module

public import SteklovLean.Realization.Analytic.FilledFirstSourceIntegrability

@[expose] public section

/-! Uniform exponential majorant of the actual exceptional first Green kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem filledFirstGreen_ordered_formula {c a r s : ℝ}
    (hc : c≠0) (hw : zeroField a=c) (hrs : r≤s) :
    filledFirstGreen c a r s=
      -((1/c+(r-a))*firstField r+Real.sinh r)*firstField s/2 := by
  rw [filledFirstGreen_eq_left hrs]
  unfold filledFirstGreenLeft
  rw [filledFirstRobin_eq_article hw,filledFirstDenominator_eq hw]
  have hy := (firstField_pos a).ne'
  field_simp [hc,hy]

theorem filledFirstGreen_ordered_bound {c a r s : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c) (har : a≤r) (hrs : r≤s) :
    |filledFirstGreen c a r s|≤7*Real.exp (r-s) := by
  have hc0 : 0<c := by linarith
  have hr0 : 0≤r := ha.trans har
  have hinv : 1/c≤2 := (div_le_iff₀ hc0).mpr (by linarith)
  have hy := abs_firstField_le_two_exp r
  rw [abs_of_pos (firstField_pos r)] at hy
  have he : Real.exp r*Real.exp (-r)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have her : Real.exp (-r)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr : r≤Real.exp r := by linarith [Real.add_one_le_exp r]
  have hprod : r*Real.exp (-r)≤1 := by
    have h := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-r)).le
    nlinarith only [h,he]
  have hcoef0 : 0≤1/c+(r-a) := by positivity
  have hcoef : 1/c+(r-a)≤2+r := by linarith only [hinv,ha]
  have hm := mul_le_mul hcoef hy (firstField_pos r).le (by linarith : 0≤2+r)
  have hsinh : Real.sinh r≤Real.exp r := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-r)]
  have hexp : 1≤Real.exp r := Real.one_le_exp_iff.mpr hr0
  have hsum : (1/c+(r-a))*firstField r+Real.sinh r≤7*Real.exp r := by
    nlinarith only [hm,her,hprod,hsinh,hexp]
  have hsum0 : 0≤(1/c+(r-a))*firstField r+Real.sinh r :=
    add_nonneg (mul_nonneg hcoef0 (firstField_pos r).le) (Real.sinh_nonneg_iff.mpr hr0)
  have hys := abs_firstField_le_two_exp s
  rw [abs_of_pos (firstField_pos s)] at hys
  have hmul := mul_le_mul hsum hys (firstField_pos s).le (by positivity : 0≤7*Real.exp r)
  rw [filledFirstGreen_ordered_formula hc0.ne' hw hrs,abs_div,abs_mul,abs_neg,
    abs_of_nonneg hsum0,abs_of_pos (firstField_pos s)]
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  have heq : Real.exp r*Real.exp (-s)=Real.exp (r-s) := by rw [← Real.exp_add]; congr 1 <;> ring
  nlinarith only [hmul,heq]

theorem abs_filledFirstGreen_bound {c a t s : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c) (ht : a≤t) (hs : a≤s) :
    |filledFirstGreen c a t s|≤7*Real.exp (-|t-s|) := by
  rcases le_total t s with hts | hst
  · have h := filledFirstGreen_ordered_bound hc ha hw ht hts
    simpa only [abs_of_nonpos (sub_nonpos.mpr hts),neg_sub] using h
  · rw [filledFirstGreen_symm]
    have h := filledFirstGreen_ordered_bound hc ha hw hs hst
    simpa only [abs_of_nonneg (sub_nonneg.mpr hst),neg_sub] using h

end Steklov.Realization.Analytic
