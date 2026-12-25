module

public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalAreaMeasure

@[expose] public section

/-! Integration against the actual parametrized area measure on the
physical coordinate cover, with a uniform proved density bound. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set MeasureTheory

theorem filledDoubling_area_integral_le_euclidean {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) {S : Set ℂ} (hS : MeasurableSet S)
    (F : ℂ → ℝ) (hF : Measurable F) (hi : IntegrableOn F S volume)
    (hF0 : ∀ z∈S, 0≤F z) (hzero : ∀ z∈S, 2≤‖z‖ → F z=0) :
    IntegrableOn F S (filledDoublingPhysicalAreaMeasure hd0 hd t.val θ0) ∧
      (∫ z in S, F z ∂filledDoublingPhysicalAreaMeasure hd0 hd t.val θ0)≤
        Real.exp 8*(∫ z in S, F z ∂volume) := by
  let w := filledDoublingPhysicalAreaWeight hd0 hd t.val θ0
  have hw : Measurable (fun z : ℂ => (w z : ℝ)) :=
    (continuous_subtype_val.comp (continuous_filledDoublingPhysicalAreaWeight hd0 hd t.val θ0)).measurable
  have hb : ∀ z∈S, (w z : ℝ)*F z≤Real.exp 8*F z := by
    intro z hz
    by_cases hzn : ‖z‖≤2
    · exact mul_le_mul_of_nonneg_right (filledDoublingPhysicalAreaWeight_le hd0 hd t θ0 hzn) (hF0 z hz)
    · rw [hzero z hz (le_of_not_ge hzn),mul_zero,mul_zero]
  have hiw : IntegrableOn (fun z : ℂ => (w z : ℝ)*F z) S volume := by
    apply (hi.const_mul (Real.exp 8)).mono' (hw.mul hF).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with z hz
    change |(w z : ℝ)*F z|≤Real.exp 8*F z
    exact (abs_of_nonneg (mul_nonneg (w z).property (hF0 z hz))).le.trans (hb z hz)
  refine ⟨(filledDoublingPhysicalAreaMeasure_integrable_iff hd0 hd t.val θ0 hS F).mpr hiw,?_⟩
  rw [filledDoublingPhysicalAreaMeasure_integral hd0 hd t.val θ0 hS F]
  have h := integral_mono_ae hiw (hi.const_mul (Real.exp 8)) (by
    filter_upwards [ae_restrict_mem hS] with z hz
    exact hb z hz)
  rw [integral_const_mul] at h
  exact h

end Steklov.Realization.Analytic
