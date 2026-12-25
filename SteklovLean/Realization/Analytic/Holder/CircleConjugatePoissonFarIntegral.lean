module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonFarEstimate

@[expose] public section

/-! # Actual far-region integrals for the conjugate Hölder estimate -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_721ceb19_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def conjugateFarIntegrand {α : ℝ≥0} (q : Source (AddCircle (2 * Real.pi)) α)
    (r h : ℝ) (θ : AddCircle (2 * Real.pi)) (x : ℝ) : ℝ :=
  (circleConjugatePoissonKernel r ((x+h : ℝ) : AddCircle (2 * Real.pi)) -
    circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))) *
      (values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ)

theorem measurable_conjugateKernel_lift (r : ℝ) :
    Measurable (fun x : ℝ => circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))) := by
  have hm := AddCircle.continuous_mk' (2 * Real.pi)
  have hS := (continuous_circleSine (2 * Real.pi) 1).comp hm
  have hD : Continuous (fun x : ℝ => circlePoissonDenominator r (x : AddCircle (2 * Real.pi))) :=
    continuous_circlePoissonDenominator.comp (continuous_const.prodMk hm)
  exact (continuous_const.mul hS).measurable.div hD.measurable

theorem measurable_conjugateFarIntegrand {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (r h : ℝ) (θ : AddCircle (2 * Real.pi)) :
    Measurable (conjugateFarIntegrand q r h θ) := by
  have hK := measurable_conjugateKernel_lift r
  have hQ : Continuous (fun x : ℝ => values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ) :=
    ((values q).continuous.comp (continuous_const.sub (AddCircle.continuous_mk' (2 * Real.pi)))).sub continuous_const
  exact ((hK.comp (continuous_id.add_const h).measurable).sub hK).mul hQ.measurable

theorem far_norm_bound {α : ℝ≥0} (q : Source (AddCircle (2 * Real.pi)) α)
    {r h δ x : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hh : |h| ≤ δ / Real.pi)
    (hx : x ∈ Ioc δ Real.pi) (θ : AddCircle (2 * Real.pi)) :
    ‖conjugateFarIntegrand q r h θ x‖ ≤
      (24 * Real.pi^2 * ‖q‖ * |h|) * x ^ ((α : ℝ)-2) := by
  have hxpos : 0 < x := hδ.trans hx.1
  have hxabs : |x| ≤ Real.pi := by rw [abs_of_pos hxpos]; exact hx.2
  have hhx : |h| ≤ |x| / Real.pi := by
    rw [abs_of_pos hxpos]
    exact hh.trans (div_le_div_of_nonneg_right hx.1.le Real.pi_pos.le)
  simpa only [conjugateFarIntegrand, Real.norm_eq_abs, abs_of_pos hxpos] using
    conjugate_far_source_integrand_bound q hr hxabs hxpos.ne' hhx θ

theorem intervalIntegrable_conjugateFarIntegrand {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r h δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hh : |h| ≤ δ / Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    IntervalIntegrable (conjugateFarIntegrand q r h θ) volume δ Real.pi := by
  have hz : (0 : ℝ) ∉ uIcc δ Real.pi := by rw [uIcc_of_le hδπ]; intro h; linarith [h.1]
  have hg := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := δ) (b := Real.pi)
    (r := (α : ℝ)-2) (Or.inr hz)).const_mul (24 * Real.pi^2 * ‖q‖ * |h|)
  apply intervalIntegrable_iff.mpr
  apply hg.def'.mono' (measurable_conjugateFarIntegrand q r h θ).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le hδπ] at hx
  exact far_norm_bound q hr hδ hh hx θ

/-- The actual positive-side far contribution has the required
h*delta^(alpha-1)/(1-alpha) estimate, uniform in the positive radius. -/
theorem abs_integral_conjugate_far_le {α : ℝ≥0} (hα : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) {r h δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hh : |h| ≤ δ / Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    |∫ x in δ..Real.pi, conjugateFarIntegrand q r h θ x| ≤
      (24 * Real.pi^2 * ‖q‖ * |h|) * (δ ^ ((α : ℝ)-1) / (1-(α : ℝ))) := by
  have hz : (0 : ℝ) ∉ uIcc δ Real.pi := by rw [uIcc_of_le hδπ]; intro h; linarith [h.1]
  have hg := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := δ) (b := Real.pi)
    (r := (α : ℝ)-2) (Or.inr hz)).const_mul (24 * Real.pi^2 * ‖q‖ * |h|)
  have hb : ∀ᵐ x : ℝ, x ∈ Ioc δ Real.pi → ‖conjugateFarIntegrand q r h θ x‖ ≤
      (24 * Real.pi^2 * ‖q‖ * |h|) * x ^ ((α : ℝ)-2) :=
    Filter.Eventually.of_forall (fun x hx => far_norm_bound q hr hδ hh hx θ)
  have he := intervalIntegral.norm_integral_le_of_norm_le hδπ hb hg
  rw [intervalIntegral.integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (integral_conjugate_far_majorant_le hα hδ hδπ) (by positivity))

end Steklov.Realization.Analytic.Holder
