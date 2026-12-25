module

public import SteklovLean.Realization.Analytic.LogPoleFullResidualScaledBound

@[expose] public section

/-! A true inverse-distance envelope for the SAME continued residual.
The cut radius only caps the singularity inside the hole. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem logPoleExteriorFlatResidualSource_change_radius {d k R S : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t : Ici (filledDoublingA d)) (hk : 0 < k)
    (hR : 0 < R) (hR1 : R ≤ 1) (hS : 0 < S) (hS1 : S ≤ 1)
    (z : halfClosedExterior R) (hz : S ≤ ‖z.val‖) :
    values (logPoleExteriorFlatResidualSource hd0 hd hα1 t.val hk hR hR1) z =
      values (logPoleExteriorFlatResidualSource hd0 hd hα1 t.val hk hS hS1)
        (⟨z.val,z.property.1,hz⟩ : halfClosedExterior S) := by
  let w : halfClosedExterior S := ⟨z.val,z.property.1,hz⟩
  have hr := logPoleExteriorFlatResidualSource_values (k := k) hd0 hd hα1 t.val hk hR hR1 t.property z
  have hs := logPoleExteriorFlatResidualSource_values (k := k) hd0 hd hα1 t.val hk hS hS1 t.property w
  exact hr.trans hs.symm

theorem abs_logPoleExteriorFlatResidualSource_le_inverse_radius {d k R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t : Ici (filledDoublingA d)) (hk : 0 < k) (hklo : 1/2 ≤ k)
    (hR : 0 < R) (hR1 : R ≤ 1) (z : halfClosedExterior R) :
    |values (logPoleExteriorFlatResidualSource hd0 hd hα1 t.val hk hR hR1) z| ≤
      (2*logPoleFullFlatResidualBudget hα1)/‖z.val‖ := by
  have hz : 0 < ‖z.val‖ := hR.trans_le z.property.2
  have hC := logPoleFullFlatResidualBudget_nonneg hα1
  by_cases hout : 2 ≤ ‖z.val‖
  · rw [logPoleExteriorFlatResidualSource_zero_outer hd0 hd hα1 t.val hk hR hR1 z hout,abs_zero]
    positivity
  by_cases hsmall : ‖z.val‖ ≤ 1
  · let w : halfClosedExterior ‖z.val‖ := ⟨z.val,z.property.1,le_rfl⟩
    have he := logPoleExteriorFlatResidualSource_change_radius hd0 hd hα1 t hk hR hR1 hz hsmall z le_rfl
    have hb := (abs_values_le_sourceScaledHolderNorm hz.le
      (logPoleExteriorFlatResidualSource hd0 hd hα1 t.val hk hz hsmall) w).trans
      (scaledNorm_logPoleExteriorFlatResidualSource_le hd0 hd hα1 t.val hk hklo hz hsmall)
    rw [he]
    exact hb.trans (div_le_div_of_nonneg_right (by linarith) hz.le)
  · let w : halfClosedExterior 1 := ⟨z.val,z.property.1,le_of_lt (lt_of_not_ge hsmall)⟩
    have he := logPoleExteriorFlatResidualSource_change_radius hd0 hd hα1 t hk hR hR1
      (by norm_num : (0 : ℝ) < 1) le_rfl z w.property.2
    have hb := (abs_values_le_sourceScaledHolderNorm (by norm_num : (0 : ℝ) ≤ 1)
      (logPoleExteriorFlatResidualSource hd0 hd hα1 t.val hk (by norm_num : (0 : ℝ) < 1) le_rfl) w).trans
      (scaledNorm_logPoleExteriorFlatResidualSource_le hd0 hd hα1 t.val hk hklo (by norm_num : (0 : ℝ) < 1) le_rfl)
    have hscalar : logPoleFullFlatResidualBudget hα1 ≤ (2*logPoleFullFlatResidualBudget hα1)/‖z.val‖ := by
      apply (le_div_iff₀ hz).mpr
      exact (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hout)) hC).trans_eq (by ring)
    rw [he]
    have hb1 : |values (logPoleExteriorFlatResidualSource hd0 hd hα1 t.val hk (by norm_num : (0 : ℝ) < 1) le_rfl) w| ≤
        logPoleFullFlatResidualBudget hα1 := by simpa only [div_one] using hb
    exact hb1.trans hscalar

theorem halfExteriorRetraction_norm_ge_max {R : ℝ} (hR : 0 < R) (z : ℂ) :
    max R ‖z‖ ≤ ‖halfExteriorRetraction R z‖ := by
  apply max_le (halfExteriorRetraction_norm_ge hR z)
  by_cases hz : R ≤ ‖z‖
  · rw [halfExteriorRetraction_eq_fold hR hz,halfExteriorFold_norm]
  · exact (le_of_lt (lt_of_not_ge hz)).trans (halfExteriorRetraction_norm_ge hR z)

theorem abs_logPoleContinuedFlatResidualSource_le_envelope {d k R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t : Ici (filledDoublingA d)) (hk : 0 < k) (hklo : 1/2 ≤ k)
    (hR : 0 < R) (hR1 : R ≤ 1) (z : ℂ) :
    |values (logPoleContinuedFlatResidualSource hd0 hd hα1 t.val hk hR hR1) z| ≤
      (2*logPoleFullFlatResidualBudget hα1)/(max R ‖z‖) := by
  have h := abs_logPoleExteriorFlatResidualSource_le_inverse_radius hd0 hd hα1 t hk hklo hR hR1
    (halfExteriorRetractionMap hR z)
  have hp : 0 < max R ‖z‖ := hR.trans_le (le_max_left _ _)
  exact h.trans (div_le_div_of_nonneg_left (by positivity [logPoleFullFlatResidualBudget_nonneg hα1]) hp
    (halfExteriorRetraction_norm_ge_max hR z))

theorem abs_logPolePhysicalInverseMetricSource_le {d k : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t0 : ℝ) (hk : 0 < k) (z : ℂ) :
    |values (logPolePhysicalInverseMetricSource hd0 hd hα1 t0 hk) z| ≤ Real.exp 8 :=
  logPoleClippedInverseMetric_bound hd0 hd t0 (t0+z.re/k)

theorem abs_logPoleContinuedMetricResidualSource_le_envelope {d R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t : Ici (filledDoublingA d)) (hR : 0 < R) (hR1 : R ≤ 1) (z : ℂ) :
    |values (logPoleContinuedMetricResidualSource hd0 hd hα1 t hR hR1) z| ≤
      (2*Real.exp 8*logPoleFullFlatResidualBudget hα1)/(max R ‖z‖) := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hklo := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have hm := abs_logPolePhysicalInverseMetricSource_le hd0 hd hα1 t.val hk z
  have hf := abs_logPoleContinuedFlatResidualSource_le_envelope hd0 hd hα1 t hk hklo hR hR1 z
  change |values (logPolePhysicalInverseMetricSource hd0 hd hα1 t.val hk) z *
    values (logPoleContinuedFlatResidualSource hd0 hd hα1 t.val hk hR hR1) z| ≤ _
  rw [abs_mul]
  exact (mul_le_mul hm hf (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

end Steklov.Realization.Analytic
