module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareNormal
public import SteklovLean.Realization.Finite.BoundaryPoleHalfTailNeumannRemainder

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite
open ArticleHalfCorrectionBoundary

/-- A primitive for the logarithmic radius away from the normal ray. -/
theorem logRadius_primitive {φ : ℝ} (hφ : φ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * (Real.log (s^2+φ^2)/2) - s + φ*Real.arctan (s/φ))
      (Real.log (Real.sqrt (t^2+φ^2))) t := by
  have hp : 0 < t^2+φ^2 := by nlinarith [sq_pos_of_ne_zero hφ, sq_nonneg t]
  have hl := (((hasDerivAt_id t).pow 2).add_const (φ^2)).log (ne_of_gt hp)
  have ha := (Real.hasDerivAt_arctan (t/φ)).comp t ((hasDerivAt_id t).div_const φ)
  have hd := (((hasDerivAt_id t).mul (hl.div_const 2)).sub (hasDerivAt_id t)).add (ha.const_mul φ)
  convert hd using 1 <;> simp only [id_eq, Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat] <;> try rfl
  rw [Real.log_sqrt hp.le]
  field_simp [ne_of_gt hp, hφ]
  ring

/-- The logarithmic radius integrates to its elementary half-plane profile. -/
theorem integral_logRadius {h φ : ℝ} (hφ : φ ≠ 0) :
    (∫ t in (0:ℝ)..h, Real.log (Real.sqrt (t^2+φ^2))) =
      h*Real.log (Real.sqrt (h^2+φ^2))-h+φ*Real.arctan (h/φ) := by
  have hc : Continuous (fun t : ℝ => Real.log (Real.sqrt (t^2+φ^2))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hp : 0 < t^2+φ^2 := by nlinarith [sq_pos_of_ne_zero hφ, sq_nonneg t]
    exact ((by fun_prop : ContinuousAt (fun t : ℝ => Real.sqrt (t^2+φ^2)) t).log
      (Real.sqrt_ne_zero'.mpr hp))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => logRadius_primitive hφ t) (hc.intervalIntegrable 0 h)
  have hp : 0 ≤ h^2+φ^2 := by positivity
  rw [Real.log_sqrt hp] at *
  simpa using hi

/-- Exact decomposition of the kernel throughout the closed physical half-strip. -/
theorem dampedLogKernel_radius_exact {t φ : ℝ} (ht : 0 ≤ t) (hφ : |φ| ≤ 1) :
    dampedLogKernel t φ = Real.log (Real.sqrt (t^2+φ^2)) - t/2 +
      smoothLogarithmicPoleCorrection (t,φ) := by
  by_cases hz : φ = 0
  · subst φ
    simpa [Real.sqrt_sq ht] using dampedLogKernel_normal_exact ht
  · have hne : ((t,φ):ℝ × ℝ) ≠ (0,0) := by
      intro he
      exact hz (congrArg Prod.snd he)
    have hstrip : |φ| ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hl := dampedLogKernel_sub_log_radius_eq_logarithmicPoleCorrection hne hstrip
    have hs := logarithmicPoleCorrection_add_half_abs_eq_smooth_physical_strip (t,φ) hstrip
    change dampedLogKernel |t| φ - Real.log (Real.sqrt (t^2+φ^2)) = logarithmicPoleCorrection (t,φ) at hl
    change logarithmicPoleCorrection (t,φ)+|t|/2 = smoothLogarithmicPoleCorrection (t,φ) at hs
    rw [abs_of_nonneg ht] at hl hs
    linarith

/-- The exact two-dimensional square-series expansion has the literal
half-tail and an integral of the smooth centered logarithmic correction. -/
theorem boundaryDampedSquareSeries_twoVariable_exact {h φ : ℝ}
    (hh : 0 ≤ h) (hsmall : |φ| ≤ 1) :
    boundaryDampedSquareSeries h φ = boundaryDampedSquareSeries 0 0 +
      h*Real.log (Real.sqrt (h^2+φ^2)) + boundaryPoleNativeHalfTail 1 (h,φ) +
      φ^2/4-h^2/4 + ∫ t in (0:ℝ)..h, smoothLogarithmicPoleCorrection (t,φ) := by
  by_cases hz : φ = 0
  · subst φ
    have he := boundaryDampedSquareSeries_normal_exact hh
    simp [boundaryPoleNativeHalfTail,edgeCorrection,Real.sqrt_sq hh]
    linarith
  · have hs : Continuous (fun t : ℝ => smoothLogarithmicPoleCorrection (t,φ)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hc := (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip (t,φ)
        (show |φ| ≤ Real.pi by linarith [Real.pi_gt_three])).continuousAt.comp
          (x := t) (f := fun t : ℝ => (t,φ)) (by fun_prop)
      simpa only [Function.comp_def] using hc
    have hl : Continuous (fun t : ℝ => Real.log (Real.sqrt (t^2+φ^2))) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hp : 0 < t^2+φ^2 := by nlinarith [sq_pos_of_ne_zero hz, sq_nonneg t]
      exact ((by fun_prop : ContinuousAt (fun t : ℝ => Real.sqrt (t^2+φ^2)) t).log
        (Real.sqrt_ne_zero'.mpr hp))
    have hid : IntervalIntegrable (fun t : ℝ => t/2) volume 0 h := (continuous_id.div_const 2).intervalIntegrable _ _
    have hcongr : (∫ t in (0:ℝ)..h, dampedLogKernel t φ) =
        ∫ t in (0:ℝ)..h, (Real.log (Real.sqrt (t^2+φ^2))-t/2+smoothLogarithmicPoleCorrection (t,φ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hh] at ht
      exact dampedLogKernel_radius_exact ht.1 hsmall
    have ha : φ*(if 0 < φ then (1:ℝ) else -1) = |φ| := by
      by_cases hp : 0 < φ
      · simp [hp, abs_of_pos hp]
      · have hn : φ ≤ 0 := le_of_not_gt hp
        simp [hp, abs_of_nonpos hn]
    rw [boundaryDampedSquareSeries_integral_all_small_angles hh hsmall,hcongr,
      intervalIntegral.integral_add ((hl.intervalIntegrable 0 h).sub hid) (hs.intervalIntegrable 0 h),
      intervalIntegral.integral_sub (hl.intervalIntegrable 0 h) hid,intervalIntegral.integral_div,
      integral_id, integral_logRadius hz]
    dsimp [boundaryPoleNativeHalfTail,edgeCorrection]
    rw [← ha]
    ring


end SteklovLean.Realization.Finite


