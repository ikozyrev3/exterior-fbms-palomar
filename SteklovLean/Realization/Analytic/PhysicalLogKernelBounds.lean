module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! Actual logarithmic kernel bounds, separating the moving near-point
singularity from the region controlled by source mass. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem logarithmic_kernel_far_bound {R d B : ℝ} (hR : 0<R) (hB : 1≤B)
    (hd : R≤d) (hdB : d≤B) :
    1+|Real.log d|≤1+|Real.log R|+Real.log B := by
  have hd0 := hR.trans_le hd
  have hlo := Real.log_le_log hR hd
  have hhi := Real.log_le_log hd0 hdB
  have hB0 := Real.log_nonneg hB
  have habs := (abs_le.mpr (show -(|Real.log R|+Real.log B)≤Real.log d ∧
      Real.log d≤|Real.log R|+Real.log B from by
    constructor
    · have h := neg_abs_le (Real.log R); linarith
    · linarith [abs_nonneg (Real.log R)]))
  linarith

theorem logarithmic_kernel_near_bound {R d : ℝ} (hR : 0<R) (hd0 : 0≤d) (hdR : d≤R) :
    1+|Real.log d|≤1+|Real.log R|+R/d := by
  by_cases hd : d=0
  · subst d
    simp only [Real.log_zero,abs_zero,div_zero,add_zero]
    linarith [abs_nonneg (Real.log R)]
  · have hdpos : 0<d := lt_of_le_of_ne hd0 (Ne.symm hd)
    have hrpos := div_pos hR hdpos
    have hrlog := Real.log_nonneg ((one_le_div hdpos).mpr hdR)
    have hrle := Real.log_le_sub_one_of_pos hrpos
    have he : Real.log d=Real.log R-Real.log (R/d) := by
      rw [Real.log_div hR.ne' hd]
      ring
    have ha := abs_sub (Real.log R) (Real.log (R/d))
    rw [← he,abs_of_nonneg hrlog] at ha
    linarith

theorem physical_far_log_source_integrable_mass_le {α : ℝ≥0} (q : Source ℂ α)
    (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {R B : ℝ} (hR : 0<R) (hB : 1≤B) (x : ℂ) {D : Set ℂ} (hD : MeasurableSet D)
    (hsep : ∀ z∈D, R≤‖x-z‖ ∧ ‖x-z‖≤B) :
    IntegrableOn (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) D volume ∧
      (∫ z in D, (1+|Real.log ‖x-z‖|)*|values q z| ∂volume)≤
        (1+|Real.log R|+Real.log B)*(∫ z in D, |values q z| ∂volume) := by
  let A := 1+|Real.log R|+Real.log B
  have hm1 : Measurable (fun z : ℂ => Real.log ‖x-z‖) :=
    ((continuous_const.sub continuous_id).norm.measurable).log
  have hm2 : Measurable (fun z : ℂ => |Real.log ‖x-z‖|) := by
    simpa only [Real.norm_eq_abs] using hm1.norm
  have hm : Measurable (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) :=
    (measurable_const.add hm2).mul (values q).continuous.abs.measurable
  have hb : ∀ z∈D, (1+|Real.log ‖x-z‖|)*|values q z|≤A*|values q z| := by
    intro z hz
    exact mul_le_mul_of_nonneg_right (logarithmic_kernel_far_bound hR hB (hsep z hz).1 (hsep z hz).2)
      (abs_nonneg _)
  have hi : IntegrableOn (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) D volume := by
    apply (hint.const_mul A).integrableOn.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    exact hb z hz
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi (hint.const_mul A).integrableOn (by
    filter_upwards [ae_restrict_mem hD] with z hz
    exact hb z hz)
  rw [integral_const_mul] at h
  exact h

end Steklov.Realization.Analytic
