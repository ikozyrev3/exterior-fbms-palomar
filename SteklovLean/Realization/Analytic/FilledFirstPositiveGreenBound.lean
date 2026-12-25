module

public import SteklovLean.Realization.Analytic.FilledFirstGreenBound

@[expose] public section

/-! A finite positive-c majorant of the actual exceptional first kernel.
The constant explicitly retains the 1/c loss near c=0. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem filledFirstGreen_ordered_positive_bound {c a r s : ℝ}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c) (har : a≤r) (hrs : r≤s) :
    |filledFirstGreen c a r s|≤(2/c+3)*Real.exp (r-s) := by
  have hc0 : 0<c := hc
  have hr0 : 0≤r := ha.trans har
  have hy := abs_firstField_le_two_exp r
  rw [abs_of_pos (firstField_pos r)] at hy
  have he : Real.exp r*Real.exp (-r)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have her : Real.exp (-r)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr : r≤Real.exp r := by linarith [Real.add_one_le_exp r]
  have hprod : r*Real.exp (-r)≤1 := by
    have h := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-r)).le
    nlinarith only [h,he]
  have hcoef0 : 0≤1/c+(r-a) := by positivity
  have hcoef : 1/c+(r-a)≤1/c+r := by linarith only [ha]
  have hm := mul_le_mul hcoef hy (firstField_pos r).le (by positivity : 0≤1/c+r)
  have hsinh : Real.sinh r≤Real.exp r := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-r)]
  have hexp : 1≤Real.exp r := Real.one_le_exp_iff.mpr hr0
  have hsum : (1/c+(r-a))*firstField r+Real.sinh r≤(2/c+3)*Real.exp r := by
    have hcomp : Real.exp (-r)≤Real.exp r := Real.exp_le_exp.mpr (by linarith)
    have hinv : 0≤2/c := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomp hinv
    simp only [div_eq_mul_inv] at hm hmul ⊢
    nlinarith only [hm,hmul,hprod,hsinh,hexp]
  have hsum0 : 0≤(1/c+(r-a))*firstField r+Real.sinh r :=
    add_nonneg (mul_nonneg hcoef0 (firstField_pos r).le) (Real.sinh_nonneg_iff.mpr hr0)
  have hys := abs_firstField_le_two_exp s
  rw [abs_of_pos (firstField_pos s)] at hys
  have hmul := mul_le_mul hsum hys (firstField_pos s).le (by positivity : 0≤(2/c+3)*Real.exp r)
  rw [filledFirstGreen_ordered_formula hc0.ne' hw hrs,abs_div,abs_mul,abs_neg,
    abs_of_nonneg hsum0,abs_of_pos (firstField_pos s)]
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  have heq : Real.exp r*Real.exp (-s)=Real.exp (r-s) := by rw [← Real.exp_add]; congr 1 <;> ring
  apply (div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ)≤2)).trans_eq
  rw [← heq]
  ring

theorem abs_filledFirstGreen_positive_bound {c a t s : ℝ}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c) (ht : a≤t) (hs : a≤s) :
    |filledFirstGreen c a t s|≤(2/c+3)*Real.exp (-|t-s|) := by
  rcases le_total t s with hts | hst
  · have h := filledFirstGreen_ordered_positive_bound hc ha hw ht hts
    simpa only [abs_of_nonpos (sub_nonpos.mpr hts),neg_sub] using h
  · rw [filledFirstGreen_symm]
    have h := filledFirstGreen_ordered_positive_bound hc ha hw hs hst
    simpa only [abs_of_nonneg (sub_nonneg.mpr hst),neg_sub] using h

end Steklov.Realization.Analytic
