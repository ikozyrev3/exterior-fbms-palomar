module

public import SteklovLean.Realization.Finite.BoundaryLogCurvature

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The original radial moments, with integrability through zero proved. -/
theorem boundaryKernel_radial_moment {b : ℝ} (hb : -1 < b) :
    IntervalIntegrable (fun r : ℝ => r ^ b) volume 0 1 ∧
      (∫ r : ℝ in 0..1, r ^ b) = 1 / (b + 1) := by
  refine ⟨intervalIntegral.intervalIntegrable_rpow' hb, ?_⟩
  rw [integral_rpow (Or.inl hb)]
  have hp : 0 < b + 1 := by linarith
  simp [Real.zero_rpow hp.ne']

/-- Exact normalization of the SOURCE positive radial weight, for every a>0. -/
theorem boundaryKernel_radial_weight_normalized {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun r : ℝ => a * r ^ (a - 1)) volume 0 1 ∧
      (∫ r : ℝ in 0..1, a * r ^ (a - 1)) = 1 := by
  obtain ⟨hi, hv⟩ := boundaryKernel_radial_moment (show -1 < a - 1 by linarith)
  refine ⟨hi.const_mul a, ?_⟩
  rw [intervalIntegral.integral_const_mul, hv]
  rw [show a - 1 + 1 = a by ring]
  field_simp

/-- The actual original coefficient 1/(n+a) is the exact radial moment. -/
theorem boundaryKernel_shifted_moment {a : ℝ} (ha : -1 < a) (k : ℕ) :
    (∫ r : ℝ in 0..1, r ^ (a + (k : ℝ))) = 1 / (((k + 1 : ℕ) : ℝ) + a) := by
  have hb : -1 < a + (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  rw [(boundaryKernel_radial_moment hb).2]
  congr 1
  push_cast
  ring

/-- Every point of the CLOSED radial interval remains nonsingular at an
angle in (0,2pi), including the r=1 endpoint. -/
theorem boundaryRadialLogDenominator_closed_pos {r theta : ℝ} (hr : r ∈ Icc 0 1)
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    0 < boundaryRadialLogDenominator r theta := by
  rcases lt_or_eq_of_le hr.2 with hh | rfl
  · exact boundaryRadialLogDenominator_pos hr.1 hh theta
  · exact boundaryRadialLogDenominator_one_pos ht ht2

/-- The weighted curvature integrand uses ACTUAL second derivatives of
the original logarithms, rather than a prescribed curvature model. -/
def boundaryKernelWeightedCurvature (a theta r : ℝ) : ℝ :=
  a * r ^ (a - 1) * (deriv (deriv (boundaryRadialLog r)) theta -
    deriv (deriv (boundaryRadialLog 1)) theta)

theorem boundaryKernelWeightedCurvature_eq_formula (a : ℝ) {r theta : ℝ}
    (hr : r ∈ Icc 0 1) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    boundaryKernelWeightedCurvature a theta r = a * r ^ (a - 1) *
      (boundaryRadialLogSecondDerivative r theta - boundaryRadialLogSecondDerivative 1 theta) := by
  unfold boundaryKernelWeightedCurvature
  rw [(boundaryRadialLog_hasSecondDerivAt r theta (boundaryRadialLogDenominator_closed_pos hr ht ht2).ne').deriv,
    (boundaryRadialLog_hasSecondDerivAt 1 theta (boundaryRadialLogDenominator_one_pos ht ht2).ne').deriv]

/-- Actual strict sign on the ENTIRE open radial interval. -/
theorem boundaryKernelWeightedCurvature_pos {a theta r : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hr1 : r < 1) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    0 < boundaryKernelWeightedCurvature a theta r := by
  unfold boundaryKernelWeightedCurvature
  exact mul_pos (mul_pos ha (Real.rpow_pos_of_pos hr _))
    (boundaryRadialLog_actual_second_difference_pos hr hr1 ht ht2)

/-- Continuity of the proved true curvature formula on the CLOSED radial
interval; no unproved regularity of a Fourier-series sum is assumed. -/
theorem boundaryKernel_curvature_formula_continuousOn {theta : ℝ}
    (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    ContinuousOn (fun r => boundaryRadialLogSecondDerivative r theta -
      boundaryRadialLogSecondDerivative 1 theta) (Icc 0 1) := by
  have hN : Continuous (fun r : ℝ => r * ((1 + r ^ 2) * Real.cos theta - 2 * r)) := by fun_prop
  have hD : Continuous (fun r : ℝ => boundaryRadialLogDenominator r theta ^ 2) := by
    unfold boundaryRadialLogDenominator
    fun_prop
  have hdiv := hN.continuousOn.div hD.continuousOn
    (fun r hr => pow_ne_zero 2 (boundaryRadialLogDenominator_closed_pos hr ht ht2).ne')
  exact hdiv.sub continuousOn_const

/-- Integrability of the ACTUAL weighted curvature, including the singular
weight at r=0 for 0<a<1. Actual curvature is replaced by its proved formula
only within an equality proof, not assumed bounded or integrable. -/
theorem boundaryKernelWeightedCurvature_intervalIntegrable {a theta : ℝ}
    (ha : 0 < a) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    IntervalIntegrable (boundaryKernelWeightedCurvature a theta) volume 0 1 := by
  have hC : ContinuousOn (fun r => boundaryRadialLogSecondDerivative r theta -
      boundaryRadialLogSecondDerivative 1 theta) (uIcc 0 1) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using boundaryKernel_curvature_formula_continuousOn ht ht2
  have hI := (boundaryKernel_radial_weight_normalized ha).1.mul_continuousOn hC
  apply hI.congr
  intro r hr
  have hr' : r ∈ Icc (0 : ℝ) 1 := by
    have hh : r ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
    exact ⟨hh.1.le, hh.2⟩
  exact (boundaryKernelWeightedCurvature_eq_formula a hr' ht ht2).symm

/-- Strict positivity of the ACTUAL weighted-curvature integral for every
a>0 and every source angle; positivity follows from a positive-measure set,
not merely one point or a proposed integrand formula. -/
theorem boundaryKernelWeightedCurvature_integral_pos {a theta : ℝ}
    (ha : 0 < a) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    0 < ∫ r : ℝ in 0..1, boundaryKernelWeightedCurvature a theta r := by
  have hI := boundaryKernelWeightedCurvature_intervalIntegrable ha ht ht2
  have hNN : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] boundaryKernelWeightedCurvature a theta := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rcases lt_or_eq_of_le hr.2 with hh | rfl
    · exact (boundaryKernelWeightedCurvature_pos ha hr.1 hh ht ht2).le
    · simp [boundaryKernelWeightedCurvature]
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hNN hI).mpr
  refine ⟨by norm_num, ?_⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (boundaryKernelWeightedCurvature a theta) ∩ Ioc 0 1 := by
    intro r hr
    exact ⟨(boundaryKernelWeightedCurvature_pos ha hr.1 hr.2 ht ht2).ne', hr.1, hr.2.le⟩
  apply lt_of_lt_of_le _ (measure_mono hsub)
  norm_num

/-- The ACTUAL Fourier coefficient is obtained by integrating the original
radial monomial; the endpoint r=0 is handled by interval integration. -/
theorem boundaryKernel_weighted_monomial_moment {a : ℝ} (ha : -1 < a) (k : ℕ) :
    IntervalIntegrable (fun r : ℝ => r ^ a * r ^ k) volume 0 1 ∧
      (∫ r : ℝ in 0..1, r ^ a * r ^ k) = 1 / (((k + 1 : ℕ) : ℝ) + a) := by
  have hb : -1 < a + (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hp (r : ℝ) (hr : 0 < r) : r ^ a * r ^ k = r ^ (a + (k : ℝ)) := by
    rw [Real.rpow_add hr, Real.rpow_natCast]
  have hI := (boundaryKernel_radial_moment hb).1
  refine ⟨hI.congr (fun r hr => ?_), ?_⟩
  · have hr' : r ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
    exact (hp r hr'.1).symm
  · rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1) (fun r hr => hp r hr.1)]
    exact boundaryKernel_shifted_moment ha k

/-- Exact integrals of EVERY finite natural Fourier partial sum. This
precedes and does not assume an infinite series/integral interchange. -/
theorem boundaryKernel_finite_radial_integral {a : ℝ} (ha : -1 < a) (theta : ℝ) (N : ℕ) :
    (∫ r : ℝ in 0..1, -(r ^ a) * ∑ k ∈ Finset.range N, r ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * theta)) =
      ∑ k ∈ Finset.range N, -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a) := by
  have he : (fun r : ℝ => -(r ^ a) * ∑ k ∈ Finset.range N, r ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * theta)) =
      (fun r : ℝ => ∑ k ∈ Finset.range N, -(r ^ a * r ^ k) * Real.cos (((k + 1 : ℕ) : ℝ) * theta)) := by
    funext r
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      (boundaryKernel_weighted_monomial_moment ha k).2]
    ring
  · intro k _
    exact ((boundaryKernel_weighted_monomial_moment ha k).1.neg).mul_const _

end SteklovLean.Realization.Finite


