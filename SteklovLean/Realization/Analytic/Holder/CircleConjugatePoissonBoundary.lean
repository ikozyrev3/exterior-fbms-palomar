module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBounds
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonMixed

@[expose] public section

/-! # Genuine dominated boundary limit of the conjugate Poisson integral
The centered integral is jointly continuous in positive radius and angle,
including radius one, for original Hölder data with positive exponent.
-/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory Filter
local instance localInstance_a65b0cab_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem normalized_circle_integral_eq_centered_interval (F : AddCircle (2 * Real.pi) → ℝ) :
    (∫ y, F y ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, F (x : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  rfl

def conjugateCenteredIntegrand {α : ℝ≥0} (q : Source (AddCircle (2 * Real.pi)) α)
    (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (x : ℝ) : ℝ :=
  circleConjugatePoissonKernel p.1.val (x : AddCircle (2 * Real.pi)) *
    (values q (p.2-(x : AddCircle (2 * Real.pi))) - values q p.2)

theorem measurable_conjugateCenteredIntegrand {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) :
    Measurable (conjugateCenteredIntegrand q p) := by
  have hm := AddCircle.continuous_mk' (2 * Real.pi)
  have hs := (continuous_circleSine (2 * Real.pi) 1).comp hm
  have hD : Continuous (fun x : ℝ => circlePoissonDenominator p.1.val (x : AddCircle (2 * Real.pi))) :=
    continuous_circlePoissonDenominator.comp (continuous_const.prodMk hm)
  have hk : Measurable (fun x : ℝ => circleConjugatePoissonKernel p.1.val (x : AddCircle (2 * Real.pi))) :=
    (continuous_const.mul hs).measurable.div hD.measurable
  have hq : Continuous (fun x : ℝ => values q (p.2-(x : AddCircle (2 * Real.pi))) - values q p.2) :=
    ((values q).continuous.comp (continuous_const.sub hm)).sub continuous_const
  exact hk.mul hq.measurable

theorem intervalIntegrable_conjugateCenteredIntegrand {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) :
    IntervalIntegrable (conjugateCenteredIntegrand q p) volume (-Real.pi) Real.pi := by
  apply intervalIntegrable_iff.mpr
  apply ((intervalIntegrable_conjugate_majorant hα).const_mul (Real.pi * ‖q‖)).def'.mono'
    (measurable_conjugateCenteredIntegrand q p).aestronglyMeasurable.restrict
  have hx0 : ∀ᵐ x : ℝ ∂volume.restrict (uIoc (-Real.pi) Real.pi), x ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_uIoc, hx0] with x hx hx0
  rw [uIoc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])] at hx
  have hxabs : |x| ≤ Real.pi := abs_le.mpr ⟨hx.1.le, hx.2⟩
  simpa only [conjugateCenteredIntegrand, Real.norm_eq_abs] using
    centered_conjugate_source_bound_of_pos q p.1.property hxabs hx0 p.2

/-- A single integrable majorant proves joint continuity of the actual
centered integral, including the singular radius one. -/
theorem continuous_conjugateCenteredIntegral {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) :
    Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) =>
      ∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand q p x) := by
  have hx0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  apply intervalIntegral.continuous_of_dominated_interval
    (bound := fun x : ℝ => Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1))
  · intro p
    exact (measurable_conjugateCenteredIntegrand q p).aestronglyMeasurable.restrict
  · intro p
    filter_upwards [hx0] with x hx0
    intro hx
    rw [uIoc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])] at hx
    have hxabs : |x| ≤ Real.pi := abs_le.mpr ⟨hx.1.le, hx.2⟩
    simpa only [conjugateCenteredIntegrand, Real.norm_eq_abs] using
      centered_conjugate_source_bound_of_pos q p.1.property hxabs hx0 p.2
  · exact (intervalIntegrable_conjugate_majorant hα).const_mul (Real.pi * ‖q‖)
  · filter_upwards [hx0] with x hx0
    intro hx
    rw [uIoc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])] at hx
    have hxabs : |x| ≤ Real.pi := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have hd : 0 < ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) - 1‖ :=
      lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hx0)) (unitCircle_chord_lower_bound hxabs)
    have hθ : (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) ≠ 1 :=
      sub_ne_zero.mp (norm_pos_iff.mp hd)
    have hk := (continuous_circleConjugatePoissonKernel_off_character _ hθ).comp
      (continuous_fst : Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) => p.1))
    have hq : Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) =>
        values q (p.2-(x : AddCircle (2 * Real.pi))) - values q p.2) :=
      ((values q).continuous.comp (continuous_snd.sub continuous_const)).sub
        ((values q).continuous.comp continuous_snd)
    exact hk.mul hq

def circleConjugatePoissonClosed {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) :
    C(Ioi (0 : ℝ) × AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun p => (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, conjugateCenteredIntegrand q p x,
    continuous_const.mul (continuous_conjugateCenteredIntegral hα q)⟩

def circleConjugatePoissonBoundary {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) : C(AddCircle (2 * Real.pi), ℝ) :=
  (circleConjugatePoissonClosed hα q).curry ⟨1, by norm_num⟩

theorem circleConjugatePoissonClosed_eq_integral {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α) (r : Ioi (0 : ℝ)) (hr1 : r.val < 1)
    (θ : AddCircle (2 * Real.pi)) :
    circleConjugatePoissonClosed hα q (r, θ) =
      circleConjugatePoissonValue r.val (sourceToContinuousCLM α q) θ := by
  rw [circleConjugatePoissonValue_centered r.property.le hr1]
  exact (normalized_circle_integral_eq_centered_interval
    (fun y => circleConjugatePoissonKernel r.val y * (values q (θ-y) - values q θ))).symm

def circleConjugatePoissonContinuous {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi), ℝ)) : C(AddCircle (2 * Real.pi), ℝ) :=
  circleKernelConvolutionMap ⟨circleConjugatePoissonKernel r, continuous_circleConjugatePoissonKernel hr0 hr1⟩ F


end Steklov.Realization.Analytic.Holder
