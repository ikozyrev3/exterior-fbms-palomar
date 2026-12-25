module

public import SteklovLean.Realization.Finite.BoundaryKernelResolvent

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The original radial logarithm vanishes at the zero radius. -/
theorem boundaryRadialLog_zero (theta : ℝ) : boundaryRadialLog 0 theta = 0 := by
  simp [boundaryRadialLog]

/-- Its divided difference extends continuously through the zero radius,
using actual radial differentiability of the original log norm. -/
theorem boundaryRadialLog_dslope_continuousOn {theta : ℝ}
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    ContinuousOn (dslope (fun r => boundaryRadialLog r theta) 0) (Icc 0 1) := by
  intro r hr
  have hd := boundaryRadialLog_radial_hasDerivAt r theta
    (boundaryRadialLogDenominator_closed_pos hr ht ht2).ne'
  by_cases hz : r = 0
  · subst r
    exact (continuousAt_dslope_same.mpr hd.differentiableAt).continuousWithinAt
  · exact ((continuousAt_dslope_of_ne hz).mpr hd.continuousAt).continuousWithinAt

/-- Exact cancellation of the source logarithm's zero, away from radius zero. -/
theorem boundaryRadialLog_dslope_factor (r theta : ℝ) :
    r * dslope (fun x => boundaryRadialLog x theta) 0 r = boundaryRadialLog r theta := by
  have hh := sub_smul_dslope (fun x => boundaryRadialLog x theta) 0 r
  simpa only [sub_zero, smul_eq_mul, boundaryRadialLog_zero] using hh

/-- The SOURCE logarithmic integrand is integrable for EVERY a>-1,
including negative a: cancellation at zero gains one full power. -/
theorem boundaryKernel_log_intervalIntegrable {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    IntervalIntegrable (fun r : ℝ => r ^ (a - 1) * boundaryRadialLog r theta) volume 0 1 := by
  have hi := (boundaryKernel_radial_moment ha).1.mul_continuousOn
    (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      boundaryRadialLog_dslope_continuousOn ht ht2)
  apply hi.congr
  intro r hr
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
  have he : r ^ (a - 1) * r = r ^ a := by
    calc
      r ^ (a - 1) * r = r ^ (a - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (a - 1 + 1) := (Real.rpow_add hr.1 _ _).symm
      _ = r ^ a := by congr 1; ring
  change r ^ a * dslope (fun x => boundaryRadialLog x theta) 0 r =
    r ^ (a - 1) * boundaryRadialLog r theta
  rw [← boundaryRadialLog_dslope_factor r theta, ← mul_assoc, he]

/-- The continuous extension of r^a*f_r through zero, even when r^a
itself diverges there. This is a derived extension of the ORIGINAL product. -/
def boundaryKernelRadialProduct (a theta r : ℝ) : ℝ :=
  r ^ (a + 1) * dslope (fun x => boundaryRadialLog x theta) 0 r

theorem boundaryKernelRadialProduct_eq {r : ℝ} (hr : 0 < r) (a theta : ℝ) :
    boundaryKernelRadialProduct a theta r = r ^ a * boundaryRadialLog r theta := by
  unfold boundaryKernelRadialProduct
  rw [Real.rpow_add hr, Real.rpow_one, mul_assoc,
    boundaryRadialLog_dslope_factor]

theorem boundaryKernelRadialProduct_continuousOn {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    ContinuousOn (boundaryKernelRadialProduct a theta) (Icc 0 1) := by
  have hp : Continuous (fun r : ℝ => r ^ (a + 1)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by linarith))
  exact hp.continuousOn.mul (boundaryRadialLog_dslope_continuousOn ht ht2)

/-- Actual product derivative on the positive radial interval, without
assuming differentiability of its singular factors at zero. -/
theorem boundaryKernelRadialProduct_hasDerivAt {a theta r : ℝ} (hr : r ∈ Ioo 0 1)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    HasDerivAt (boundaryKernelRadialProduct a theta)
      (a * r ^ (a - 1) * boundaryRadialLog r theta - r ^ a * boundaryRadialResolvent r theta) r := by
  have hh := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hr.1.ne')).mul
    (boundaryRadialLog_radial_hasDerivAt r theta
      (boundaryRadialLogDenominator_closed_pos ⟨hr.1.le, hr.2.le⟩ ht ht2).ne')
  have he : boundaryKernelRadialProduct a theta =ᶠ[𝓝 r]
      (fun x => x ^ a * boundaryRadialLog x theta) := by
    filter_upwards [Ioi_mem_nhds hr.1] with x hx
    exact boundaryKernelRadialProduct_eq hx a theta
  convert hh.congr_of_eventuallyEq he using 1 <;> first | rfl | ring

/-- Source equation (Kintegral), on its FULL stated parameter range a>-1.
The boundary term at zero is proved by the continuous divided-difference
extension; no integration-by-parts identity is assumed. -/
theorem boundaryShiftKernel_eq_log_integral {a theta : ℝ} (ha : -1 < a)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    boundaryShiftKernel a theta = boundaryRadialLog 1 theta -
      a * ∫ r : ℝ in 0..1, r ^ (a - 1) * boundaryRadialLog r theta := by
  have hlog := boundaryKernel_log_intervalIntegrable ha ht ht2
  have hres := boundaryKernel_resolvent_intervalIntegrable ha ht ht2
  have hpos : IntervalIntegrable (fun r : ℝ => r ^ a * boundaryRadialResolvent r theta) volume 0 1 := by
    convert hres.neg using 1; first | rfl | (funext r; simp only [Pi.neg_apply, neg_mul, neg_neg])
  have hI : IntervalIntegrable (fun r : ℝ => a * r ^ (a - 1) * boundaryRadialLog r theta -
      r ^ a * boundaryRadialResolvent r theta) volume 0 1 := by
    convert (hlog.const_mul a).sub hpos using 1; first | rfl | (funext r; ring)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) (boundaryKernelRadialProduct_continuousOn ha ht ht2)
    (fun r hr => boundaryKernelRadialProduct_hasDerivAt hr ht ht2) hI
  have hzero : boundaryKernelRadialProduct a theta 0 = 0 := by
    simp [boundaryKernelRadialProduct, Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
  have hone : boundaryKernelRadialProduct a theta 1 = boundaryRadialLog 1 theta := by
    rw [boundaryKernelRadialProduct_eq (by norm_num : (0 : ℝ) < 1), Real.one_rpow, one_mul]
  rw [hzero, hone, sub_zero, intervalIntegral.integral_sub (by
    convert hlog.const_mul a using 1; first | rfl | (funext r; ring)) hpos] at hh
  have hm : (∫ r : ℝ in 0..1, a * r ^ (a - 1) * boundaryRadialLog r theta) =
      a * ∫ r : ℝ in 0..1, r ^ (a - 1) * boundaryRadialLog r theta := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [hm] at hh
  rw [boundaryShiftKernel_eq_radialIntegral ha ht ht2]
  have hn : (∫ r : ℝ in 0..1, -(r ^ a) * boundaryRadialResolvent r theta) =
      -(∫ r : ℝ in 0..1, r ^ a * boundaryRadialResolvent r theta) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [hn]
  linarith

end SteklovLean.Realization.Finite


