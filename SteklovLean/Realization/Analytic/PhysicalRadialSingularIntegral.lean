module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Exact Euclidean radial integration for the locally integrable inverse
radius singularity, later used to dominate the moving logarithmic kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory

theorem complex_ball_radial_integral (f : ℝ → ℝ) (R : ℝ) :
    (∫ z in Metric.ball (0:ℂ) R, f ‖z‖ ∂volume)=
      2*Real.pi*(∫ r in Ioo 0 R, r*f r ∂volume) := by
  classical
  let g : ℝ → ℝ := (Iio R).indicator f
  have hl : (∫ z in Metric.ball (0:ℂ) R, f ‖z‖ ∂volume)=∫ z : ℂ, g ‖z‖ ∂volume := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with z
    simp only [g,Set.indicator,Metric.mem_ball,dist_zero_right,Set.mem_Iio]
  have hr : (∫ r in Ioi (0:ℝ), r*g r ∂volume)=∫ r in Ioo 0 R, r*f r ∂volume := by
    calc
      _ = ∫ r in Ioi (0:ℝ), (Iio R).indicator (fun r => r*f r) r ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases h : r<R <;> simp [g,Set.indicator,h]
      _ = ∫ r in Ioi (0:ℝ)∩Iio R, r*f r ∂volume := setIntegral_indicator measurableSet_Iio
      _ = _ := by congr 1
  have hu : volume.real (Metric.ball (0:ℂ) 1)=Real.pi := by
    simp [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,NNReal.coe_real_pi]
  rw [hl]
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) g
  simpa only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,nsmul_eq_mul,smul_eq_mul,hu,hr,Nat.cast_ofNat,mul_assoc] using h

theorem complex_inverse_radius_integrableOn_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => 1/‖z‖) (Metric.ball (0:ℂ) R) volume := by
  apply (integrableOn_fun_norm_addHaar (volume : Measure ℂ) (f := fun r : ℝ => 1/r)).mpr
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul]
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 R) volume := integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  apply hc.congr_fun _ measurableSet_Ioo
  intro r hr
  simp only [mul_one_div_cancel hr.1.ne']

theorem complex_inverse_radius_integral_ball {R : ℝ} (hR : 0≤R) :
    (∫ z in Metric.ball (0:ℂ) R, 1/‖z‖ ∂volume)=2*Real.pi*R := by
  rw [complex_ball_radial_integral]
  have he : (∫ r in Ioo (0:ℝ) R, r*(1/r) ∂volume)=R := by
    calc
      _ = ∫ _ in Ioo (0:ℝ) R, (1:ℝ) ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        exact mul_one_div_cancel hr.1.ne'
      _ = R := by simp [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal hR]
  rw [he]

end Steklov.Realization.Analytic
