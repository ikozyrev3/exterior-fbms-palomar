module

public import SteklovLean.Realization.Finite.SelfForceDiagonal

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The ORIGINAL exceptional Green coefficient at arbitrary two heights,
with the critical Robin normalization actually canceled. -/
theorem greenFirstKernel_twoHeight_formula {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t s : ℝ) :
    2 * greenFirstKernel c t s =
      -Real.sinh (min t s) * radialSech (max t s) -
        (min t s - Real.artanh c + c⁻¹) * radialSech (min t s) * radialSech (max t s) := by
  have hp : greenFirstRobin c (min t s) * greenDecayingMode c 1 (max t s) =
      (1 + c) * (radialSech (min t s) + c *
        ((min t s - Real.artanh c) * radialSech (min t s) + Real.sinh (min t s))) * radialSech (max t s) := by
    rw [greenFirstRobin, firstModeGrowing, greenDecayingMode_one_eq_sech]
    calc
      _ = (Real.sqrt (1 - c ^ 2) * Real.exp (Real.artanh c)) *
          (radialSech (min t s) + c * ((min t s - Real.artanh c) * radialSech (min t s) + Real.sinh (min t s))) *
          radialSech (max t s) := by ring
      _ = _ := by rw [sqrt_mul_exp_artanh hc hc1]
  rw [greenFirstKernel, hp, greenModeNu_one]
  have hcp : 1 + c ≠ 0 := by linarith
  field_simp [hc.ne', hcp]
  ring

/-- A genuine global bound for the original exceptional decaying solution. -/
theorem radialSech_exp_bound (t : ℝ) : |radialSech t| ≤ 2 * Real.exp (-t) := by
  rw [← exp_neg_mul_one_add_radialW, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hw := abs_le.mp (radialW_abs_le_one t)
  have hb : |1 + radialW t| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  nlinarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos (-t)).le]

/-- Exact identity behind the direct-logarithm subtraction at frequency ONE. -/
theorem exp_gap_cosh_sub_sinh (u v : ℝ) :
    Real.exp (u - v) * Real.cosh v - Real.sinh u =
      (Real.exp (u - 2 * v) + Real.exp (-u)) / 2 := by
  have h1 : Real.exp (u - v) * Real.exp v = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (u - v) * Real.exp (-v) = Real.exp (u - 2 * v) := by rw [← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, Real.sinh_eq]
  nlinarith [h1,h2]

/-- Actual cancellation of the leading first-mode exponential, uniformly
on BOTH large heights, including their equality. -/
theorem firstMode_directLog_error_bound {a u v : ℝ} (ha : a ≤ u) (huv : u ≤ v) :
    |Real.exp (u - v) - Real.sinh u * radialSech v| ≤ 2 * Real.exp (-2 * a) := by
  have he : Real.exp (u - v) - Real.sinh u * radialSech v =
      (Real.exp (u - 2 * v) + Real.exp (-u)) * radialSech v / 2 := by
    have hh := exp_gap_cosh_sub_sinh u v
    unfold radialSech
    field_simp [(Real.cosh_pos v).ne']
    rw [show u - v * 2 = u - 2 * v by ring]
    nlinarith [hh]
  have hs0 : 0 < radialSech v := by unfold radialSech; positivity
  have hex1 : Real.exp (u - 3 * v) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by linarith)
  have hex2 : Real.exp (-u - v) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by linarith)
  have hE1 : Real.exp (u - 2 * v) * Real.exp (-v) = Real.exp (u - 3 * v) := by rw [← Real.exp_add]; congr 1; ring
  have hE2 : Real.exp (-u) * Real.exp (-v) = Real.exp (-u - v) := by rw [← Real.exp_add, sub_eq_add_neg]
  rw [he, abs_of_pos (by positivity)]
  have hh := radialSech_exp_bound v
  rw [abs_of_pos hs0] at hh
  have hmul := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ Real.exp (u - 2 * v) + Real.exp (-u) by positivity)
  nlinarith [hE1,hE2]


/-- Full original n=1 coefficient after direct-logarithmic subtraction,
with an explicit two-height decay bound and its original affine factor. -/
theorem greenFirstKernel_regularized_far_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {a t s : ℝ} (ht : a ≤ t) (hs : a ≤ s) :
    |2 * greenFirstKernel c t s + Real.exp (-|t - s|)| ≤
      (2 + 4 * |min t s - Real.artanh c + c⁻¹|) * Real.exp (-2 * a) := by
  have hmin : a ≤ min t s := le_min ht hs
  have hmax : a ≤ max t s := le_max_of_le_left ht
  have he : -|t - s| = min t s - max t s := by
    by_cases h : t ≤ s
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h, max_eq_right h]
      ring
    · have h' : s ≤ t := le_of_not_ge h
      rw [abs_of_nonneg (sub_nonneg.mpr h'), min_eq_right h', max_eq_left h']
      ring
  have hprod : |radialSech (min t s) * radialSech (max t s)| ≤ 4 * Real.exp (-2 * a) := by
    rw [abs_mul]
    have hh := mul_le_mul (radialSech_exp_bound (min t s)) (radialSech_exp_bound (max t s))
      (abs_nonneg _) (by positivity : 0 ≤ 2 * Real.exp (-min t s))
    have he' : Real.exp (-min t s) * Real.exp (-max t s) ≤ Real.exp (-2 * a) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith
  rw [greenFirstKernel_twoHeight_formula hc hc1, he]
  calc
    _ = |(Real.exp (min t s - max t s) - Real.sinh (min t s) * radialSech (max t s)) -
        (min t s - Real.artanh c + c⁻¹) * (radialSech (min t s) * radialSech (max t s))| := by congr 1; ring
    _ ≤ |Real.exp (min t s - max t s) - Real.sinh (min t s) * radialSech (max t s)| +
        |(min t s - Real.artanh c + c⁻¹) * (radialSech (min t s) * radialSech (max t s))| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      nlinarith [firstMode_directLog_error_bound hmin (min_le_max : min t s ≤ max t s),
        mul_le_mul_of_nonneg_left hprod (abs_nonneg (min t s - Real.artanh c + c⁻¹))]

end SteklovLean.Realization.Finite


