module

public import SteklovLean.Realization.Finite.BoundaryKernelParameterLimit
public import SteklovLean.Realization.Finite.SelfForceDiagonal

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Asymptotics
namespace SteklovLean.Realization.Finite

/-- A global exponential estimate for the ORIGINAL sech-squared amplitude. -/
theorem radialSech_sq_exp_bound (t : ℝ) :
    radialSech t ^ 2 ≤ 4 * Real.exp (-2 * t) := by
  have hw := radialW_abs_le_one t
  have hwp : (1 + radialW t) ^ 2 ≤ 4 := by
    have hh := abs_le.mp hw
    nlinarith [sq_nonneg (radialW t)]
  have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← exp_neg_mul_one_add_radialW t, mul_pow, he]
  nlinarith [mul_le_mul_of_nonneg_left hwp (Real.exp_pos (-2 * t)).le]

/-- The ORIGINAL vertical translation profile approaches one at its
actual exponential rate, uniformly without a parameter-dependent constant. -/
theorem one_sub_radialW_exp_bound (t : ℝ) :
    |1 - radialW t| ≤ 2 * Real.exp (-2 * t) := by
  have he : 1 - radialW t = 2 / (Real.exp (2 * t) + 1) := by
    unfold radialW
    rw [Real.tanh_eq, Real.exp_neg]
    have hex : Real.exp (2 * t) = Real.exp t ^ 2 := by
      rw [show 2 * t = (2 : ℕ) * t by norm_num, Real.exp_nat_mul]
    rw [hex]
    field_simp
    ring
  rw [he, abs_of_pos (by positivity : (0 : ℝ) < 2 / (Real.exp (2 * t) + 1)),
    show -2 * t = -(2 * t) by ring, Real.exp_neg]
  have hp := Real.exp_pos (2 * t)
  apply (div_le_iff₀ (by positivity : 0 < Real.exp (2 * t) + 1)).mpr
  field_simp
  nlinarith


/-- Literal moving height T=t0+10*log(1/d) from source lem:kernellimit. -/
def realizationCriticalHeight (d : ℝ) : ℝ :=
  Real.artanh (realizationCriticalParameter d) + 10 * Real.log (1 / d)

theorem realizationCriticalParameter_ge_half {d : ℝ} (hd : d ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ realizationCriticalParameter d := by
  have hn : 0 ≤ realizationCriticalParameter d := Real.sqrt_nonneg _
  have hs : realizationCriticalParameter d ^ 2 = (1 - d) / 2 := by
    unfold realizationCriticalParameter
    exact Real.sq_sqrt (by linarith)
  nlinarith

/-- Exact ORIGINAL source height scale, not an assumed asymptotic:
the radial exponential at T+x is d^20 times its actual x factor. -/
theorem realizationCriticalHeight_exp_shift {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Real.exp (-2 * (realizationCriticalHeight d + x - Real.artanh (realizationCriticalParameter d))) =
      d ^ (20 : ℕ) * Real.exp (-2 * x) := by
  have he : -2 * (realizationCriticalHeight d + x - Real.artanh (realizationCriticalParameter d)) =
      (20 : ℝ) * Real.log d + (-2 * x) := by
    unfold realizationCriticalHeight
    rw [one_div, Real.log_inv]
    ring
  rw [he, Real.exp_add, show (20 : ℝ) * Real.log d = (20 : ℕ) * Real.log d by norm_num,
    Real.exp_nat_mul, Real.exp_log hd]


end SteklovLean.Realization.Finite


