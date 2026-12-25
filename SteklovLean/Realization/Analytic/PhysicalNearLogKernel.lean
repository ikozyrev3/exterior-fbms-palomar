module

public import SteklovLean.Realization.Analytic.PhysicalLogKernelBounds
public import SteklovLean.Realization.Analytic.PhysicalMovingSingularIntegral

@[expose] public section

/-! Integrability and a uniform Euclidean integral bound for the true
moving logarithmic singularity on its whole near disk. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory

theorem complex_moving_log_kernel_integral_le {R : ℝ} (hR : 0<R) (x : ℂ) :
    IntegrableOn (fun z : ℂ => 1+|Real.log ‖x-z‖|) (Metric.ball x R) volume ∧
      (∫ z in Metric.ball x R, 1+|Real.log ‖x-z‖| ∂volume)≤
        Real.pi*R^2*(3+|Real.log R|) := by
  obtain ⟨hi,hi_eq⟩ := complex_moving_inverse_radius_integral hR.le x
  let A := 1+|Real.log R|
  have hc : IntegrableOn (fun _ : ℂ => A) (Metric.ball x R) volume :=
    integrableOn_const (by rw [Complex.volume_ball]; finiteness)
  have hmajor := hc.add (hi.const_mul R)
  have hm1 : Measurable (fun z : ℂ => Real.log ‖x-z‖) :=
    ((continuous_const.sub continuous_id).norm.measurable).log
  have hm : Measurable (fun z : ℂ => 1+|Real.log ‖x-z‖|) := by
    have ha : Measurable (fun z : ℂ => |Real.log ‖x-z‖|) := by
      simpa only [Real.norm_eq_abs] using hm1.norm
    exact measurable_const.add ha
  have hb : ∀ z∈Metric.ball x R, 1+|Real.log ‖x-z‖|≤A+R*(1/‖x-z‖) := by
    intro z hz
    have hd : ‖x-z‖≤R := le_of_lt (by simpa only [Metric.mem_ball,dist_eq_norm'] using hz)
    simpa only [div_eq_mul_inv,one_mul] using logarithmic_kernel_near_bound hR (norm_nonneg (x-z)) hd
  have hk : IntegrableOn (fun z : ℂ => 1+|Real.log ‖x-z‖|) (Metric.ball x R) volume := by
    apply hmajor.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1+|Real.log ‖x-z‖|)]
    exact hb z hz
  refine ⟨hk,?_⟩
  have hh := integral_mono_ae hk hmajor (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hb z hz)
  simp only [Pi.add_apply] at hh
  rw [integral_add hc (hi.const_mul R),integral_const_mul,hi_eq,setIntegral_const] at hh
  have harea : volume.real (Metric.ball x R)=Real.pi*R^2 := by
    simp [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le,NNReal.coe_real_pi,mul_comm]
  rw [harea] at hh
  have halg (L : ℝ) : (Real.pi*R^2)*(1+L)+R*(2*Real.pi*R)=Real.pi*R^2*(3+L) := by ring
  exact hh.trans_eq (halg _)

end Steklov.Realization.Analytic
