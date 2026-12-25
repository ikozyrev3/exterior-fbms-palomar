module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonFarIntegral

@[expose] public section

/-! # The actual negative-side far integral, by reflection of its real variable -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_759c647a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem reflected_far_norm_bound {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r h δ x : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hh : |h| ≤ δ / Real.pi)
    (hx : x ∈ Ioc δ Real.pi) (θ : AddCircle (2 * Real.pi)) :
    ‖conjugateFarIntegrand q r h θ (-x)‖ ≤
      (24 * Real.pi^2 * ‖q‖ * |h|) * x ^ ((α : ℝ)-2) := by
  have hxpos : 0 < x := hδ.trans hx.1
  have hxabs : |-x| ≤ Real.pi := by rw [abs_neg, abs_of_pos hxpos]; exact hx.2
  have hhx : |h| ≤ |-x| / Real.pi := by
    rw [abs_neg, abs_of_pos hxpos]
    exact hh.trans (div_le_div_of_nonneg_right hx.1.le Real.pi_pos.le)
  simpa only [conjugateFarIntegrand, Real.norm_eq_abs, abs_neg, abs_of_pos hxpos] using
    conjugate_far_source_integrand_bound q hr hxabs (neg_ne_zero.mpr hxpos.ne') hhx θ

theorem reflected_far_intervalIntegrable {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r h δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hh : |h| ≤ δ / Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    IntervalIntegrable (fun x : ℝ => conjugateFarIntegrand q r h θ (-x)) volume δ Real.pi := by
  have hz : (0 : ℝ) ∉ uIcc δ Real.pi := by rw [uIcc_of_le hδπ]; intro h; linarith [h.1]
  have hg := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := δ) (b := Real.pi)
    (r := (α : ℝ)-2) (Or.inr hz)).const_mul (24 * Real.pi^2 * ‖q‖ * |h|)
  apply intervalIntegrable_iff.mpr
  apply hg.def'.mono'
    ((measurable_conjugateFarIntegrand q r h θ).comp measurable_neg).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le hδπ] at hx
  exact reflected_far_norm_bound q hr hδ hh hx θ

theorem intervalIntegrable_conjugate_negative_far {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r h δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hh : |h| ≤ δ / Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    IntervalIntegrable (conjugateFarIntegrand q r h θ) volume (-Real.pi) (-δ) := by
  rw [IntervalIntegrable.iff_comp_neg]
  simpa only [neg_neg] using (reflected_far_intervalIntegrable q hr hδ hδπ hh θ).symm

theorem abs_integral_conjugate_negative_far_le {α : ℝ≥0} (hα : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) {r h δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hh : |h| ≤ δ / Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    |∫ x in (-Real.pi)..(-δ), conjugateFarIntegrand q r h θ x| ≤
      (24 * Real.pi^2 * ‖q‖ * |h|) * (δ ^ ((α : ℝ)-1) / (1-(α : ℝ))) := by
  have he := intervalIntegral.integral_comp_neg (a := δ) (b := Real.pi) (conjugateFarIntegrand q r h θ)
  rw [← he]
  have hz : (0 : ℝ) ∉ uIcc δ Real.pi := by rw [uIcc_of_le hδπ]; intro h; linarith [h.1]
  have hg := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := δ) (b := Real.pi)
    (r := (α : ℝ)-2) (Or.inr hz)).const_mul (24 * Real.pi^2 * ‖q‖ * |h|)
  have hb : ∀ᵐ x : ℝ, x ∈ Ioc δ Real.pi → ‖conjugateFarIntegrand q r h θ (-x)‖ ≤
      (24 * Real.pi^2 * ‖q‖ * |h|) * x ^ ((α : ℝ)-2) :=
    Filter.Eventually.of_forall (fun x hx => reflected_far_norm_bound q hr hδ hh hx θ)
  have hi := intervalIntegral.norm_integral_le_of_norm_le hδπ hb hg
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (integral_conjugate_far_majorant_le hα hδ hδπ) (by positivity))

theorem abs_integral_conjugate_two_sided_far_le {α : ℝ≥0} (hα : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) {r h δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hh : |h| ≤ δ / Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    |(∫ x in (-Real.pi)..(-δ), conjugateFarIntegrand q r h θ x) +
      (∫ x in δ..Real.pi, conjugateFarIntegrand q r h θ x)| ≤
      (48 * Real.pi^2 * ‖q‖ * |h|) * (δ ^ ((α : ℝ)-1) / (1-(α : ℝ))) := by
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_integral_conjugate_negative_far_le hα q hr hδ hδπ hh θ)
    (abs_integral_conjugate_far_le hα q hr hδ hδπ hh θ)).trans_eq (by ring))

end Steklov.Realization.Analytic.Holder
