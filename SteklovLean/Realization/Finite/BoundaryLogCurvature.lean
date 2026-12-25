module

public import SteklovLean.Realization.Finite.BoundaryShiftKernel

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Literal f_r from the source, not a definition by a proposed curvature. -/
def boundaryRadialLog (r theta : ℝ) : ℝ :=
  Real.log ‖1 - (r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)‖

def boundaryRadialLogDenominator (r theta : ℝ) : ℝ := 1 - 2 * r * Real.cos theta + r ^ 2

/-- Exact norm calculation for the original complex logarithm. -/
theorem boundaryRadialLog_norm_sq (r theta : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)‖ ^ 2 = boundaryRadialLogDenominator r theta := by
  simp [Complex.sq_norm, Complex.normSq_apply, boundaryRadialLogDenominator,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [congrArg (fun x : ℝ => r ^ 2 * x) (Real.sin_sq_add_cos_sq theta)]

/-- Exact half-log formula, derived from the ACTUAL complex norm. -/
theorem boundaryRadialLog_eq_half_log (r theta : ℝ) :
    boundaryRadialLog r theta = Real.log (boundaryRadialLogDenominator r theta) / 2 := by
  rw [← boundaryRadialLog_norm_sq, Real.log_pow]
  unfold boundaryRadialLog
  norm_num

/-- Genuine denominator positivity for the interior radial kernels. -/
theorem boundaryRadialLogDenominator_pos {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (theta : ℝ) :
    0 < boundaryRadialLogDenominator r theta := by
  have hcos := Real.cos_le_one theta
  have hh : 0 ≤ 2 * r * (1 - Real.cos theta) := mul_nonneg (by linarith) (by linarith)
  unfold boundaryRadialLogDenominator
  nlinarith [sq_pos_of_pos (show 0 < 1 - r by linarith)]

/-- The actual angular cosine is strictly below one throughout the source interval. -/
theorem boundary_cos_lt_one {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    Real.cos theta < 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < theta / 2 by linarith) (show theta / 2 < Real.pi by linarith)
  have hc := Real.cos_two_mul (theta / 2)
  rw [show 2 * (theta / 2) = theta by ring] at hc
  nlinarith [Real.sin_sq_add_cos_sq (theta / 2)]

theorem boundaryRadialLogDenominator_one_pos {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    0 < boundaryRadialLogDenominator 1 theta := by
  unfold boundaryRadialLogDenominator
  linarith [boundary_cos_lt_one ht ht2]

def boundaryRadialLogFirstDerivative (r theta : ℝ) : ℝ :=
  r * Real.sin theta / boundaryRadialLogDenominator r theta

def boundaryRadialLogSecondDerivative (r theta : ℝ) : ℝ :=
  r * ((1 + r ^ 2) * Real.cos theta - 2 * r) / boundaryRadialLogDenominator r theta ^ 2

theorem boundaryRadialLogDenominator_hasDerivAt (r theta : ℝ) :
    HasDerivAt (boundaryRadialLogDenominator r) (2 * r * Real.sin theta) theta := by
  have hh := (((Real.hasDerivAt_cos theta).const_mul (-2 * r)).const_add 1).add_const (r ^ 2)
  convert hh using 1 <;> first | rfl | (funext x; unfold boundaryRadialLogDenominator; ring) | ring

/-- ACTUAL first derivative of the original source f_r. -/
theorem boundaryRadialLog_hasDerivAt (r theta : ℝ) (hd : boundaryRadialLogDenominator r theta ≠ 0) :
    HasDerivAt (boundaryRadialLog r) (boundaryRadialLogFirstDerivative r theta) theta := by
  have hh := ((boundaryRadialLogDenominator_hasDerivAt r theta).log hd).div_const 2
  have he : boundaryRadialLog r = (fun x => Real.log (boundaryRadialLogDenominator r x) / 2) :=
    funext (boundaryRadialLog_eq_half_log r)
  rw [he]
  convert hh using 1 <;> first | rfl | (unfold boundaryRadialLogFirstDerivative; ring)

/-- ACTUAL derivative of the proved first-derivative expression. -/
theorem boundaryRadialLogFirstDerivative_hasDerivAt (r theta : ℝ)
    (hd : boundaryRadialLogDenominator r theta ≠ 0) :
    HasDerivAt (boundaryRadialLogFirstDerivative r) (boundaryRadialLogSecondDerivative r theta) theta := by
  have hh := ((Real.hasDerivAt_sin theta).const_mul r).div
    (boundaryRadialLogDenominator_hasDerivAt r theta) hd
  change HasDerivAt (boundaryRadialLogFirstDerivative r) _ theta at hh
  apply hh.congr_deriv
  unfold boundaryRadialLogSecondDerivative
  congr 1
  unfold boundaryRadialLogDenominator
  linear_combination -2 * r ^ 2 * (Real.sin_sq_add_cos_sq theta)

/-- The true SECOND derivative of the ORIGINAL f_r is computed via a
proved local equality of its actual first derivative, not a totalized deriv
at an unproved differentiability point. -/
theorem boundaryRadialLog_hasSecondDerivAt (r theta : ℝ)
    (hd : boundaryRadialLogDenominator r theta ≠ 0) :
    HasDerivAt (deriv (boundaryRadialLog r)) (boundaryRadialLogSecondDerivative r theta) theta := by
  have hC : Continuous (boundaryRadialLogDenominator r) := by unfold boundaryRadialLogDenominator; fun_prop
  have he : deriv (boundaryRadialLog r) =ᶠ[𝓝 theta] boundaryRadialLogFirstDerivative r := by
    filter_upwards [hC.continuousAt.eventually_ne hd] with x hx
    exact (boundaryRadialLog_hasDerivAt r x hx).deriv
  exact (boundaryRadialLogFirstDerivative_hasDerivAt r theta hd).congr_of_eventuallyEq he

/-- Joint smoothness of the ORIGINAL logarithmic kernel at every nonsingular
parameter/angle pair, proved from the actual norm identity. -/
theorem boundaryRadialLog_contDiffAt (r theta : ℝ) (hd : boundaryRadialLogDenominator r theta ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => boundaryRadialLog x.1 x.2) (r, theta) := by
  have hC : ContDiff ℝ ∞ (fun x : ℝ × ℝ => boundaryRadialLogDenominator x.1 x.2) := by
    unfold boundaryRadialLogDenominator
    fun_prop
  have hCx : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => boundaryRadialLogDenominator x.1 x.2) (r, theta) := hC.contDiffAt
  have hh := (contDiffAt_const (c := (1 / 2 : ℝ))).mul (hCx.log hd)
  have he : (fun x : ℝ × ℝ => boundaryRadialLog x.1 x.2) =
      (fun x : ℝ × ℝ => (1 / 2 : ℝ) * Real.log (boundaryRadialLogDenominator x.1 x.2)) := by
    funext x
    rw [boundaryRadialLog_eq_half_log]
    ring
  rw [he]
  exact hh

/-- Exact unit-radius curvature, before any integral argument. -/
theorem boundaryRadialLogSecondDerivative_one {theta : ℝ} (hu : Real.cos theta < 1) :
    boundaryRadialLogSecondDerivative 1 theta = -1 / (2 * (1 - Real.cos theta)) := by
  have hU : 1 - Real.cos theta ≠ 0 := by linarith
  unfold boundaryRadialLogSecondDerivative boundaryRadialLogDenominator
  have he : 1 - 2 * Real.cos theta + 1 = 2 * (1 - Real.cos theta) := by ring
  norm_num only [one_pow, one_mul]
  rw [he]
  field_simp
  ring

/-- EXACT factorization from the source proof for the difference of the
PROVED actual curvature expressions. -/
theorem boundaryRadialLogSecondDerivative_difference {r theta : ℝ}
    (hu : Real.cos theta < 1) (hd : boundaryRadialLogDenominator r theta ≠ 0) :
    boundaryRadialLogSecondDerivative r theta - boundaryRadialLogSecondDerivative 1 theta =
      (1 - r) ^ 2 * ((1 - r) ^ 2 + 2 * r * (1 - Real.cos theta) * (Real.cos theta + 2)) /
        (2 * (1 - Real.cos theta) * boundaryRadialLogDenominator r theta ^ 2) := by
  rw [boundaryRadialLogSecondDerivative_one hu]
  have hU : 1 - Real.cos theta ≠ 0 := by linarith
  unfold boundaryRadialLogSecondDerivative
  field_simp
  unfold boundaryRadialLogDenominator
  ring

/-- Strict positivity of the actual curvature difference for EVERY
0<r<1 and EVERY angle in the full original interval (0,2pi). -/
theorem boundaryRadialLogSecondDerivative_difference_pos {r theta : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    0 < boundaryRadialLogSecondDerivative r theta - boundaryRadialLogSecondDerivative 1 theta := by
  have hD := boundaryRadialLogDenominator_pos hr.le hr1 theta
  have hU := boundary_cos_lt_one ht ht2
  have hgap : 0 < 1 - r := by linarith
  have hangle : 0 < 1 - Real.cos theta := by linarith
  have hangle2 : 0 < Real.cos theta + 2 := by linarith [Real.neg_one_le_cos theta]
  rw [boundaryRadialLogSecondDerivative_difference hU hD.ne']
  positivity

/-- The source comparison is between ACTUAL second derivatives of the
ORIGINAL logarithms, not candidate rational curvatures alone. -/
theorem boundaryRadialLog_actual_second_difference_pos {r theta : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    0 < deriv (deriv (boundaryRadialLog r)) theta - deriv (deriv (boundaryRadialLog 1)) theta := by
  rw [(boundaryRadialLog_hasSecondDerivAt r theta (boundaryRadialLogDenominator_pos hr.le hr1 theta).ne').deriv,
    (boundaryRadialLog_hasSecondDerivAt 1 theta (boundaryRadialLogDenominator_one_pos ht ht2).ne').deriv]
  exact boundaryRadialLogSecondDerivative_difference_pos hr hr1 ht ht2

/-- Actual unit-radius kernel has strictly negative second derivative. -/
theorem boundaryRadialLog_one_actual_second_neg {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    deriv (deriv (boundaryRadialLog 1)) theta < 0 := by
  rw [(boundaryRadialLog_hasSecondDerivAt 1 theta (boundaryRadialLogDenominator_one_pos ht ht2).ne').deriv,
    boundaryRadialLogSecondDerivative_one (boundary_cos_lt_one ht ht2)]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith [boundary_cos_lt_one ht ht2])

/-- No phase singularity occurs in the original open angular interval. -/
theorem boundary_phase_ne_one {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    Complex.exp ((theta : ℂ) * Complex.I) ≠ 1 := by
  intro he
  have hh : Real.cos theta = 1 := by simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re] using congrArg Complex.re he
  linarith [boundary_cos_lt_one ht ht2]

/-- Exact germ equality of the ACTUAL conditionally convergent K_0 and
its ORIGINAL logarithm, on the full nonsingular angular interval. -/
theorem boundaryShiftKernel_zero_eventually_log {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    boundaryShiftKernel 0 =ᶠ[𝓝 theta] boundaryRadialLog 1 := by
  filter_upwards [isOpen_Ioo.mem_nhds (show theta ∈ Ioo 0 (2 * Real.pi) from ⟨ht, ht2⟩)] with x hx
  simpa only [boundaryRadialLog, Complex.ofReal_one, one_mul] using
    boundaryShiftKernel_zero (boundary_phase_ne_one hx.1 hx.2)


theorem boundaryShiftKernel_zero_second_neg {theta : ℝ} (ht : 0 < theta) (ht2 : theta < 2 * Real.pi) :
    deriv (deriv (boundaryShiftKernel 0)) theta < 0 := by
  rw [(boundaryShiftKernel_zero_eventually_log ht ht2).deriv.deriv_eq]
  exact boundaryRadialLog_one_actual_second_neg ht ht2


end SteklovLean.Realization.Finite


