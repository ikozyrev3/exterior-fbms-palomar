module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareIntegral
public import SteklovLean.Realization.Finite.CenteredLogQuadratic

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Exact cancellation of the flat logarithm on the normal ray, including
its totalized endpoint value at the pole. -/
theorem dampedLogKernel_normal_exact {t : ℝ} (ht : 0 ≤ t) :
    dampedLogKernel t 0 = Real.log t - t/2 + smoothLogarithmicPoleCorrection (t,0) := by
  by_cases hz : t = 0
  · subst t
    simp [dampedLogKernel,smoothLogarithmicPoleCorrection_zero]
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hne : ((t,0):ℝ × ℝ) ≠ (0,0) := by
      intro he
      exact hz (congrArg Prod.fst he)
    have hl := dampedLogKernel_sub_log_radius_eq_logarithmicPoleCorrection hne
      (show |(0:ℝ)| ≤ Real.pi by simp [Real.pi_pos.le])
    have hs := logarithmicPoleCorrection_add_half_abs_eq_smooth_physical_strip (t,0)
      (show |(0:ℝ)| ≤ Real.pi by simp [Real.pi_pos.le])
    have hsqrt : Real.sqrt (t^2+(0:ℝ)^2) = t := by simp [Real.sqrt_sq ht]
    change dampedLogKernel |t| 0 - Real.log (Real.sqrt (t^2+(0:ℝ)^2)) = logarithmicPoleCorrection (t,0) at hl
    change logarithmicPoleCorrection (t,0)+|t|/2 = smoothLogarithmicPoleCorrection (t,0) at hs
    rw [abs_of_pos hp,hsqrt] at hl
    rw [abs_of_pos hp] at hs
    linarith

/-- Along the singular normal ray the damped logarithm is interval
integrable all the way to the source. -/
theorem dampedLogKernel_normal_intervalIntegrable {h : ℝ} (hh : 0 ≤ h) :
    IntervalIntegrable (fun t : ℝ => dampedLogKernel t 0) volume 0 h := by
  have hs : Continuous (fun t : ℝ => smoothLogarithmicPoleCorrection (t,0)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc := (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip (t,0)
      (show |(0:ℝ)| ≤ Real.pi by simp [Real.pi_pos.le])).continuousAt.comp
        (x := t) (f := fun t : ℝ => (t,0)) (by fun_prop)
    simpa only [Function.comp_def] using hc
  have hlog : IntervalIntegrable Real.log volume 0 h := intervalIntegral.intervalIntegrable_log'
  have hid : IntervalIntegrable (fun t : ℝ => t/2) volume 0 h := (continuous_id.div_const 2).intervalIntegrable _ _
  have hmodel := (hlog.sub hid).add (hs.intervalIntegrable 0 h)
  apply hmodel.congr
  intro t ht
  have ht' : 0 ≤ t := by
    rw [uIoc_of_le hh] at ht
    exact ht.1.le
  exact (dampedLogKernel_normal_exact ht').symm

/-- The universal inverse-square series admits its exact radial integral
representation on the previously excluded singular normal ray. -/
theorem boundaryDampedSquareSeries_normal_integral {h : ℝ} (hh : 0 ≤ h) :
    boundaryDampedSquareSeries h 0 = boundaryDampedSquareSeries 0 0 +
      ∫ t in (0:ℝ)..h, dampedLogKernel t 0 := by
  have hS : ContinuousOn (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1} := by
    intro q hq
    exact boundaryDampedSquareSeries_continuousWithinAt hq
  have hSon : ContinuousOn (fun t : ℝ => boundaryDampedSquareSeries t 0) (Icc 0 h) := by
    have hm : MapsTo (fun t : ℝ => (t,0)) (Icc 0 h) {q : ℝ × ℝ | 0 ≤ q.1} := by
      intro t ht
      exact ht.1
    simpa only [Function.comp_def] using hS.comp
      (show ContinuousOn (fun t : ℝ => (t,0)) (Icc 0 h) by fun_prop) hm
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh hSon
    (fun t ht => boundaryDampedSquareSeries_hasDerivAt_radial ht.1 0)
    (dampedLogKernel_normal_intervalIntegrable hh)
  linarith
/-- The exact normal-ray expansion retains the entire smooth centered
logarithmic correction as its integral remainder. -/
theorem boundaryDampedSquareSeries_normal_exact {h : ℝ} (hh : 0 ≤ h) :
    boundaryDampedSquareSeries h 0 = boundaryDampedSquareSeries 0 0 +
      h*Real.log h-h-h^2/4 +
      ∫ t in (0:ℝ)..h, smoothLogarithmicPoleCorrection (t,0) := by
  have hs : Continuous (fun t : ℝ => smoothLogarithmicPoleCorrection (t,0)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc := (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip (t,0)
      (show |(0:ℝ)| ≤ Real.pi by simp [Real.pi_pos.le])).continuousAt.comp
        (x := t) (f := fun t : ℝ => (t,0)) (by fun_prop)
    simpa only [Function.comp_def] using hc
  have hlog : IntervalIntegrable Real.log volume 0 h := intervalIntegral.intervalIntegrable_log'
  have hid : IntervalIntegrable (fun t : ℝ => t/2) volume 0 h := (continuous_id.div_const 2).intervalIntegrable _ _
  have hcongr : (∫ t in (0:ℝ)..h, dampedLogKernel t 0) =
      ∫ t in (0:ℝ)..h, (Real.log t-t/2+smoothLogarithmicPoleCorrection (t,0)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hh] at ht
    exact dampedLogKernel_normal_exact ht.1
  rw [boundaryDampedSquareSeries_normal_integral hh,hcongr,
    intervalIntegral.integral_add (hlog.sub hid) (hs.intervalIntegrable 0 h),
    intervalIntegral.integral_sub hlog hid,intervalIntegral.integral_div,
    integral_log_from_zero,integral_id]
  ring

/-- On the normal ray the leading square series has the exact h log h-h
profile, with an explicit quadratic term and a cubic remainder. -/
theorem boundaryDampedSquareSeries_normal_cubic_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h →
      |boundaryDampedSquareSeries h 0 - boundaryDampedSquareSeries 0 0 -
        (h*Real.log h-h-h^2/4)| ≤ C*h^3 := by
  obtain ⟨C,hC,hbound⟩ := centeredLog_quadratic_and_gradient_bound
  refine ⟨C,hC,?_⟩
  intro h hh
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h) (C := C*h^2)
    (show ∀ t ∈ uIoc (0:ℝ) h, ‖smoothLogarithmicPoleCorrection (t,0)‖ ≤ C*h^2 from by
      intro t ht
      rw [uIoc_of_le hh] at ht
      have h0 : 0 ≤ t := ht.1.le
      have h1 : t ≤ h := ht.2
      have hstrip : |((t,0):ℝ × ℝ).2| ≤ Real.pi := by simp [Real.pi_pos.le]
      have hb := (hbound (t,0) hstrip).1
      have hnorm : ‖((t,0):ℝ × ℝ)‖ = t := by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg h0,max_eq_left h0]
      rw [hnorm] at hb
      rw [Real.norm_eq_abs]
      exact hb.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC.le))
  have he := boundaryDampedSquareSeries_normal_exact hh
  have hid : boundaryDampedSquareSeries h 0 - boundaryDampedSquareSeries 0 0 -
      (h*Real.log h-h-h^2/4) = ∫ t in (0:ℝ)..h, smoothLogarithmicPoleCorrection (t,0) := by linarith
  rw [hid]
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hh] at hnorm
  nlinarith

/-- The boundary-to-interior integral formula now covers every small angle,
including the singular normal ray. -/
theorem boundaryDampedSquareSeries_integral_all_small_angles {h φ : ℝ}
    (hh : 0 ≤ h) (hsmall : |φ| ≤ 1) :
    boundaryDampedSquareSeries h φ = boundaryDampedSquareSeries 0 0 -
      (Real.pi*|φ|/2-φ^2/4) + ∫ t in (0:ℝ)..h, dampedLogKernel t φ := by
  by_cases hz : φ = 0
  · subst φ
    simpa using boundaryDampedSquareSeries_normal_integral hh
  · have hpi : |φ| < Real.pi := by linarith [Real.pi_gt_three]
    have hangle : (φ : Real.Angle) ≠ 0 := by
      intro he
      have hh' := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hpi).1,(abs_lt.mp hpi).2.le⟩
      rw [he] at hh'
      exact hz (by simpa using hh'.symm)
    exact boundaryDampedSquareSeries_integral_from_boundary hh hangle (by linarith [Real.pi_gt_three])

end SteklovLean.Realization.Finite


