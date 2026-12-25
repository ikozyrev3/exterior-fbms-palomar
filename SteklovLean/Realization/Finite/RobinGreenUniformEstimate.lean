module

public import SteklovLean.Realization.Finite.RobinGreenKernelFormula

@[expose] public section

/-! A numerical uniform form of the higher Green coefficient remainder.
All constants are independent of frequency, both pole coordinates and c∈(0,1). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace SteklovLean.Realization.Finite

/-- The direct quadratic amplitude differs from n²-1 by at most 3n. -/
theorem greenModeProduct_error {r x y : ℝ} (hr : 2 ≤ r)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(r + x) * (r + y) - (r ^ 2 - 1)| ≤ 3 * r := by
  have hsum : |x + y| ≤ 2 := (abs_add_le x y).trans (by linarith)
  have hxy : |x * y| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hx hy (abs_nonneg y) (by norm_num : (0 : ℝ) ≤ 1)
  have hxy1 : |x * y + 1| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith [hxy])
  calc
    _ = |r * (x + y) + (x * y + 1)| := by congr 1 <;> ring
    _ ≤ |r * (x + y)| + |x * y + 1| := abs_add_le _ _
    _ = r * |x + y| + |x * y + 1| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ r * 2 + 2 := add_le_add (mul_le_mul_of_nonneg_left hsum (by linarith)) hxy1
    _ ≤ 3 * r := by linarith

theorem greenModeProduct_bound {r x y : ℝ} (hr : 2 ≤ r)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(r + x) * (r + y)| ≤ 4 * r ^ 2 := by
  have hx' : |r + x| ≤ 2 * r := (abs_add_le r x).trans (by
    rw [abs_of_nonneg (by linarith)]
    linarith)
  have hy' : |r + y| ≤ 2 * r := (abs_add_le r y).trans (by
    rw [abs_of_nonneg (by linarith)]
    linarith)
  rw [abs_mul]
  have h := mul_le_mul hx' hy' (abs_nonneg (r + y)) (by linarith : 0 ≤ 2 * r)
  nlinarith [h]

/-- The reflection error is uniform even when c approaches either endpoint. -/
theorem greenReflectedProduct_error {r k x y : ℝ} (hr : 2 ≤ r)
    (hk : |k - 1| ≤ 8 / r) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |k * (r + x) * (r + y) - (r ^ 2 - 1)| ≤ 35 * r := by
  have hB := greenModeProduct_bound hr hx hy
  have hE := greenModeProduct_error hr hx hy
  calc
    _ = |(k - 1) * ((r + x) * (r + y)) + ((r + x) * (r + y) - (r ^ 2 - 1))| := by
      congr 1 <;> ring
    _ ≤ |(k - 1) * ((r + x) * (r + y))| + |(r + x) * (r + y) - (r ^ 2 - 1)| := abs_add_le _ _
    _ = |k - 1| * |(r + x) * (r + y)| + |(r + x) * (r + y) - (r ^ 2 - 1)| := by rw [abs_mul]
    _ ≤ (8 / r) * (4 * r ^ 2) + 3 * r :=
      add_le_add (mul_le_mul hk hB (abs_nonneg _) (by positivity)) hE
    _ = 35 * r := by field_simp; ring

/-- Algebraic estimate for the exact two-term kernel; its hypotheses are
amplitude bounds, not an assumed Green remainder. -/
theorem greenTwoTermKernel_error {r k x y u v E F : ℝ} (hr : 2 ≤ r)
    (hk : |k - 1| ≤ 8 / r) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    |-(E * (r - x) * (r + y) + k * F * (r + u) * (r + v)) /
        (2 * r * (r ^ 2 - 1)) + (E + F) / (2 * r)| ≤ 35 * (E + F) / r ^ 2 := by
  have hrpos : 0 < r := by linarith
  have hs : 0 < r ^ 2 - 1 := by nlinarith
  have hD : 0 < 2 * r * (r ^ 2 - 1) := by positivity
  have hA : |(r - x) * (r + y) - (r ^ 2 - 1)| ≤ 3 * r := by
    simpa only [sub_eq_add_neg, abs_neg] using greenModeProduct_error hr
      (show |-x| ≤ 1 by simpa using hx) hy
  have hB := greenReflectedProduct_error hr hk hu hv
  have he : -(E * (r - x) * (r + y) + k * F * (r + u) * (r + v)) /
        (2 * r * (r ^ 2 - 1)) + (E + F) / (2 * r) =
      -(E * ((r - x) * (r + y) - (r ^ 2 - 1)) +
        F * (k * (r + u) * (r + v) - (r ^ 2 - 1))) / (2 * r * (r ^ 2 - 1)) := by
    field_simp [hrpos.ne', hs.ne']
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hD]
  have hnum : |E * ((r - x) * (r + y) - (r ^ 2 - 1)) +
      F * (k * (r + u) * (r + v) - (r ^ 2 - 1))| ≤ (35 * r) * (E + F) := by
    calc
      _ ≤ |E * ((r - x) * (r + y) - (r ^ 2 - 1))| +
          |F * (k * (r + u) * (r + v) - (r ^ 2 - 1))| := abs_add_le _ _
      _ = E * |(r - x) * (r + y) - (r ^ 2 - 1)| +
          F * |k * (r + u) * (r + v) - (r ^ 2 - 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hE, abs_of_nonneg hF]
      _ ≤ E * (3 * r) + F * (35 * r) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hE) (mul_le_mul_of_nonneg_left hB hF)
      _ ≤ (35 * r) * (E + F) := by nlinarith [mul_nonneg hE hrpos.le]
  have hcoef : (35 * r) / (2 * r * (r ^ 2 - 1)) ≤ 35 / r ^ 2 := by
    apply (div_le_div_iff₀ hD (sq_pos_of_pos hrpos)).mpr
    have hsq : r ^ 2 / 2 ≤ r ^ 2 - 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 * r)
    nlinarith [hmul]
  calc
    _ ≤ ((35 * r) * (E + F)) / (2 * r * (r ^ 2 - 1)) := div_le_div_of_nonneg_right hnum hD.le
    _ = ((35 * r) / (2 * r * (r ^ 2 - 1))) * (E + F) := by ring
    _ ≤ (35 / r ^ 2) * (E + F) := mul_le_mul_of_nonneg_right hcoef (add_nonneg hE hF)
    _ = _ := by ring

/-- The full uniform higher-kernel remainder of lem:green, with the explicit
constant 35. Valid for ALL real t,s, hence in particular uniformly t,s≥t0. -/
theorem greenHigherKernel_uniform_remainder {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    |greenHigherKernel c n t s +
      (Real.exp (-(n : ℝ) * |t - s|) +
        Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) / (2 * (n : ℝ))| ≤
      35 * (Real.exp (-(n : ℝ) * |t - s|) +
        Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c))) / (n : ℝ) ^ 2 := by
  rw [greenHigherKernel_source_formula]
  apply greenTwoTermKernel_error
  · exact_mod_cast hn
  · exact greenModeReflection_bound hc hc1 hn
  · exact radialW_abs_le_one _
  · exact radialW_abs_le_one _
  · exact radialW_abs_le_one _
  · exact radialW_abs_le_one _
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le


end SteklovLean.Realization.Finite


