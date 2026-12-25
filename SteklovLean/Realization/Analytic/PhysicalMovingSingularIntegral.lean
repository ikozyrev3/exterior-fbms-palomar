module

public import SteklovLean.Realization.Analytic.PhysicalRadialSingularIntegral

@[expose] public section

/-! Translation of the genuine singular integrals to an arbitrary moving
observation point, preserving Euclidean Lebesgue measure. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory

theorem complex_ball_sub_left_integrable_iff (f : ℂ → ℝ) (x : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ => f (x-z)) (Metric.ball x R) volume ↔
      IntegrableOn f (Metric.ball (0:ℂ) R) volume := by
  classical
  have he : (fun z : ℂ => (Metric.ball (0:ℂ) R).indicator f (x-z))=
      (Metric.ball x R).indicator (fun z : ℂ => f (x-z)) := by
    funext z
    have hc : x-z∈Metric.ball (0:ℂ) R ↔ z∈Metric.ball x R := by
      simp only [Metric.mem_ball,dist_zero_right,dist_eq_norm',zero_sub,norm_neg]
    by_cases hz : z∈Metric.ball x R
    · rw [Set.indicator_of_mem (hc.mpr hz),Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem (not_congr hc |>.mpr hz),Set.indicator_of_notMem hz]
  have h := integrable_comp_sub_left ((Metric.ball (0:ℂ) R).indicator f) x (μ := volume)
  rw [he,integrable_indicator_iff measurableSet_ball,integrable_indicator_iff measurableSet_ball] at h
  exact h

theorem complex_ball_sub_left_integral (f : ℂ → ℝ) (x : ℂ) (R : ℝ) :
    (∫ z in Metric.ball x R, f (x-z) ∂volume)=∫ z in Metric.ball (0:ℂ) R, f z ∂volume := by
  classical
  have he : (fun z : ℂ => (Metric.ball (0:ℂ) R).indicator f (x-z))=
      (Metric.ball x R).indicator (fun z : ℂ => f (x-z)) := by
    funext z
    have hc : x-z∈Metric.ball (0:ℂ) R ↔ z∈Metric.ball x R := by
      simp only [Metric.mem_ball,dist_zero_right,dist_eq_norm',zero_sub,norm_neg]
    by_cases hz : z∈Metric.ball x R
    · rw [Set.indicator_of_mem (hc.mpr hz),Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem (not_congr hc |>.mpr hz),Set.indicator_of_notMem hz]
  have h := integral_sub_left_eq_self ((Metric.ball (0:ℂ) R).indicator f) volume x
  rw [he,integral_indicator measurableSet_ball,integral_indicator measurableSet_ball] at h
  exact h

theorem complex_moving_inverse_radius_integral {R : ℝ} (hR : 0≤R) (x : ℂ) :
    IntegrableOn (fun z : ℂ => 1/‖x-z‖) (Metric.ball x R) volume ∧
      (∫ z in Metric.ball x R, 1/‖x-z‖ ∂volume)=2*Real.pi*R := by
  exact ⟨(complex_ball_sub_left_integrable_iff (fun z : ℂ => 1/‖z‖) x R).mpr
    (complex_inverse_radius_integrableOn_ball R),
    (complex_ball_sub_left_integral (fun z : ℂ => 1/‖z‖) x R).trans (complex_inverse_radius_integral_ball hR)⟩

end Steklov.Realization.Analytic
