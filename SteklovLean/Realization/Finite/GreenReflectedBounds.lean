module

public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Finite.GreenDirectRemainder

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Uniform bound for the ORIGINAL reflection coefficient. -/
theorem greenModeReflection_abs_le_five {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) : |greenModeReflection c n| ≤ 5 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have h8 : 8 / (n : ℝ) ≤ 4 := (div_le_iff₀ hnp).mpr (by linarith)
  calc
    _ = |(greenModeReflection c n - 1) + 1| := by congr 1; ring
    _ ≤ |greenModeReflection c n - 1| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ 5 := by rw [abs_one]; linarith [greenModeReflection_bound hc hc1 hn]

/-- Actual source decaying modes, with a common frequency normalization. -/
theorem greenDecayingMode_two_frequency_bound (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |greenDecayingMode c n t| ≤ 2 * (n : ℝ) * Real.exp (-(n : ℝ) * (t - Real.artanh c)) := by
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh := greenDecayingMode_bound c n t
  calc
    _ ≤ Real.exp (-(n : ℝ) * (t - Real.artanh c)) * ((n : ℝ) + 1) := hh
    _ ≤ _ := by nlinarith [Real.exp_pos (-(n : ℝ) * (t - Real.artanh c))]

/-- Actual derivatives of original decaying modes have a polynomial times
exponential bound, without assuming a derivative formula. -/
theorem greenDecayingMode_deriv_three_square_bound (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |deriv (greenDecayingMode c n) t| ≤
      3 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (t - Real.artanh c)) := by
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw := abs_le.mp (radialW_abs_le_one t)
  have hp0 : 0 ≤ 1 - radialW t ^ 2 := by nlinarith
  have hp1 : |1 - radialW t ^ 2| ≤ 1 := by rw [abs_of_nonneg hp0]; nlinarith [sq_nonneg (radialW t)]
  have ha : |(n : ℝ) + radialW t| ≤ 2 * (n : ℝ) := by
    have hh := abs_add_le (n : ℝ) (radialW t)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ n by linarith)] at hh
    linarith [radialW_abs_le_one t]
  have hb : |(1 - radialW t ^ 2) - (n : ℝ) * ((n : ℝ) + radialW t)| ≤ 3 * (n : ℝ) ^ 2 := by
    calc
      _ ≤ |1 - radialW t ^ 2| + |(n : ℝ) * ((n : ℝ) + radialW t)| := abs_sub _ _
      _ ≤ 1 + (n : ℝ) * (2 * (n : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ n by linarith)]
        exact add_le_add hp1 (mul_le_mul_of_nonneg_left ha (by linarith))
      _ ≤ _ := by nlinarith
  rw [(greenDecayingMode_derivative c n t).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(n : ℝ) * (t - Real.artanh c)) * (3 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by ring

/-- Actual radial derivative of the original reflected coefficient. -/
def greenReflectedDerivative (c : ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  greenModeReflection c n * deriv (greenDecayingMode c n) t * greenDecayingMode c n s /
    (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))

theorem greenReflectedCorrection_hasDerivAt (c : ℝ) (n : ℕ) (s t : ℝ) :
    HasDerivAt (fun u => greenReflectedCorrection c n u s) (greenReflectedDerivative c n t s) t := by
  have he : (fun u => greenReflectedCorrection c n u s) =
      (fun u => greenModeReflection c n * greenDecayingMode c n u * greenDecayingMode c n s /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) :=
    funext (fun u => greenReflectedCorrection_eq_product c n u s)
  rw [he]
  have hh := (((greenDecayingMode_derivative c n t).const_mul (greenModeReflection c n)).mul_const
    (greenDecayingMode c n s)).div_const (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))
  exact hh.congr_deriv (by rw [← (greenDecayingMode_derivative c n t).deriv]; rfl)

theorem greenReflectedCorrection_contDiff (c : ℝ) (n : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (fun t => greenReflectedCorrection c n t s) := by
  rw [funext (fun t => greenReflectedCorrection_eq_product c n t s)]
  exact (((contDiff_const.mul (greenDecayingMode_contDiff c n)).mul contDiff_const).div_const _)

theorem greenReflectedDerivative_continuous (c : ℝ) (n : ℕ) (s : ℝ) :
    Continuous (fun t => greenReflectedDerivative c n t s) := by
  have hd : Continuous (deriv (greenDecayingMode c n)) :=
    (contDiff_infty_iff_deriv.mp (greenDecayingMode_contDiff c n)).2.continuous
  unfold greenReflectedDerivative
  fun_prop

/-- Product of the original radial exponentials is exactly the source
reflected exponential, with no asymptotic substitution. -/
theorem greenReflected_exp_product (c : ℝ) (n : ℕ) (t s : ℝ) :
    Real.exp (-(n : ℝ) * (t - Real.artanh c)) * Real.exp (-(n : ℝ) * (s - Real.artanh c)) =
      Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Uniform angular-frequency control on the ACTUAL reflected coefficient. -/
theorem greenReflectedCorrection_frequency_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    (n : ℝ) * |greenReflectedCorrection c n t s| ≤
      20 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hden := greenHigher_denominator_ge_cube hn
  have hdp : 0 < 2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := lt_of_lt_of_le (pow_pos hnp 3) hden
  have hnum : |greenModeReflection c n * greenDecayingMode c n t * greenDecayingMode c n s| ≤
      20 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (5 * (2 * (n : ℝ) * Real.exp (-(n : ℝ) * (t - Real.artanh c)))) *
          (2 * (n : ℝ) * Real.exp (-(n : ℝ) * (s - Real.artanh c))) :=
        mul_le_mul (mul_le_mul (greenModeReflection_abs_le_five hc hc1 hn)
          (greenDecayingMode_two_frequency_bound c (by omega : 1 ≤ n) t) (abs_nonneg _) (by norm_num))
          (greenDecayingMode_two_frequency_bound c (by omega : 1 ≤ n) s) (abs_nonneg _) (by positivity)
      _ = _ := by rw [← greenReflected_exp_product c n t s]; ring
  rw [greenReflectedCorrection_eq_product, abs_div, abs_of_pos hdp, ← mul_div_assoc]
  apply (div_le_iff₀ hdp).mpr
  calc
    _ ≤ (n : ℝ) * (20 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) :=
      mul_le_mul_of_nonneg_left hnum hnp.le
    _ = (20 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) * (n : ℝ) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- Uniform bound on the ACTUAL radial derivative of the reflected part. -/
theorem greenReflectedDerivative_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    |greenReflectedDerivative c n t s| ≤
      30 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hden := greenHigher_denominator_ge_cube hn
  have hdp : 0 < 2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := lt_of_lt_of_le (pow_pos hnp 3) hden
  have hnum : |greenModeReflection c n * deriv (greenDecayingMode c n) t * greenDecayingMode c n s| ≤
      30 * (n : ℝ) ^ 3 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (5 * (3 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (t - Real.artanh c)))) *
          (2 * (n : ℝ) * Real.exp (-(n : ℝ) * (s - Real.artanh c))) :=
        mul_le_mul (mul_le_mul (greenModeReflection_abs_le_five hc hc1 hn)
          (greenDecayingMode_deriv_three_square_bound c (by omega : 1 ≤ n) t) (abs_nonneg _) (by norm_num))
          (greenDecayingMode_two_frequency_bound c (by omega : 1 ≤ n) s) (abs_nonneg _) (by positivity)
      _ = _ := by rw [← greenReflected_exp_product c n t s]; ring
  unfold greenReflectedDerivative
  rw [abs_div, abs_of_pos hdp]
  apply (div_le_iff₀ hdp).mpr
  calc
    _ ≤ 30 * (n : ℝ) ^ 3 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := hnum
    _ = (30 * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) * (n : ℝ) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- An interior source supplies an actual geometric majorant uniformly
up to the physical boundary in the other radial variable. -/
theorem greenReflected_exp_le_source_gap (c : ℝ) (n : ℕ) {t : ℝ}
    (ht : Real.artanh c ≤ t) (s : ℝ) :
    Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) ≤
      Real.exp (-(n : ℝ) * (s - Real.artanh c)) := by
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end SteklovLean.Realization.Finite


