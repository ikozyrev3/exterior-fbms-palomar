module

public import SteklovLean.Realization.Analytic.PhysicalNearLogKernel

@[expose] public section

/-! The moving near logarithmic potential of a bounded physical source;
its singularity is integrated, not cut off or assumed integrable. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem physical_near_log_source_integrable_bound {α : ℝ≥0} (q : Source ℂ α)
    {R B : ℝ} (hR : 0<R) (hB : 0≤B) (x : ℂ) (hq : ∀ z : ℂ, |values q z|≤B) :
    IntegrableOn (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) (Metric.ball x R) volume ∧
      (∫ z in Metric.ball x R, (1+|Real.log ‖x-z‖|)*|values q z| ∂volume)≤
        (Real.pi*R^2*(3+|Real.log R|))*B := by
  obtain ⟨hi,hin⟩ := complex_moving_log_kernel_integral_le hR x
  have hm1 : Measurable (fun z : ℂ => Real.log ‖x-z‖) :=
    ((continuous_const.sub continuous_id).norm.measurable).log
  have hm2 : Measurable (fun z : ℂ => |Real.log ‖x-z‖|) := by
    simpa only [Real.norm_eq_abs] using hm1.norm
  have hm : Measurable (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) :=
    (measurable_const.add hm2).mul (values q).continuous.abs.measurable
  have hb (z : ℂ) : (1+|Real.log ‖x-z‖|)*|values q z|≤(1+|Real.log ‖x-z‖|)*B :=
    mul_le_mul_of_nonneg_left (hq z) (by positivity)
  have hk : IntegrableOn (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) (Metric.ball x R) volume := by
    apply (hi.mul_const B).mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    exact hb z
  refine ⟨hk,?_⟩
  have h := integral_mono_ae hk (hi.mul_const B) (Filter.Eventually.of_forall hb)
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right hin hB)

theorem physical_near_log_source_inverse_radius_bound {α : ℝ≥0} (q : Source ℂ α)
    {R C N : ℝ} (hR : 0<R) (hC : 0≤C) (hN : 0≤N) (x : ℂ)
    (hq : ∀ z : ℂ, |values q z|≤(C/R)*N) :
    IntegrableOn (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) (Metric.ball x R) volume ∧
      (∫ z in Metric.ball x R, (1+|Real.log ‖x-z‖|)*|values q z| ∂volume)≤
        Real.pi*C*R*(3+|Real.log R|)*N := by
  obtain ⟨hi,hn⟩ := physical_near_log_source_integrable_bound q hR (mul_nonneg (div_nonneg hC hR.le) hN) x hq
  have halg (c n L : ℝ) : (Real.pi*R^2*(3+L))*((c/R)*n)=Real.pi*c*R*(3+L)*n := by
    field_simp [hR.ne']
    <;> ring
  exact ⟨hi,hn.trans_eq (halg _ _ _)⟩

end Steklov.Realization.Analytic
