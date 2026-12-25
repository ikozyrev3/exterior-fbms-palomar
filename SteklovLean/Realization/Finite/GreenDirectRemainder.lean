module

public import SteklovLean.Realization.Finite.GreenPoleFirstJet
public import SteklovLean.Realization.Finite.RobinGreenKernelFormula

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The ORIGINAL radial potential profile is globally 1-Lipschitz. -/
theorem radialW_lipschitz : LipschitzWith 1 radialW := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (radialW_derivative t).differentiableAt)
  intro t
  have hw := abs_le.mp (radialW_abs_le_one t)
  have hp : 0 ≤ 1 - radialW t ^ 2 := by nlinarith
  have hb : ‖deriv radialW t‖ ≤ (1 : ℝ) := by
    rw [(radialW_derivative t).deriv, Real.norm_eq_abs, abs_of_nonneg hp]
    nlinarith [sq_nonneg (radialW t)]
  exact_mod_cast hb

theorem radialW_sub_abs_le (t s : ℝ) : |radialW t - radialW s| ≤ |t - s| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using radialW_lipschitz.dist_le_mul t s

/-- Exponential damping absorbs a full frequency times radial displacement. -/
theorem green_damped_displacement_bound (r h : ℝ) :
    r * h * Real.exp (-r * h) ≤ 1 := by
  have hb := Real.mul_exp_neg_le_exp_neg_one (r * h)
  have he : Real.exp (-1) ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr (by norm_num)
  simpa only [neg_mul] using hb.trans he

/-- Direct remainder after removing ONLY the actual direct logarithmic
Fourier coefficient from the source higher-mode formula. -/
def greenDirectRemainder (n : ℕ) (t s : ℝ) : ℝ :=
  -Real.exp (-(n : ℝ) * |t - s|) *
    ((n : ℝ) * (radialW (max t s) - radialW (min t s)) + 1 - radialW t * radialW s) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))

/-- The actual reflected part of the source coefficient, retained exactly. -/
def greenReflectedCorrection (c : ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  greenModeReflection c n * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) *
    ((n : ℝ) + radialW t) * ((n : ℝ) + radialW s) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))

/-- Exact decomposition of the ORIGINAL directly regularized coefficient.
Neither direct nor reflected remainder is an assumed error term. -/
theorem robinGreenDirectRegularizedCoefficient_eq_parts (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    robinGreenDirectRegularizedCoefficient c n t s =
      greenDirectRemainder n t s - greenReflectedCorrection c n t s := by
  have he : robinGreenCoefficient c n t s = greenHigherKernel c n t s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_comm 2 k, robinGreenCoefficient_add_two]
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold robinGreenDirectRegularizedCoefficient greenDirectRemainder greenReflectedCorrection
  rw [he, greenHigherKernel_source_formula]
  rcases le_total t s with h | h
  · simp only [min_eq_left h, max_eq_right h]
    field_simp
    ring
  · simp only [min_eq_right h, max_eq_left h]
    field_simp
    ring

/-- The actual reflected correction is a product of the ORIGINAL decaying
source modes, making its interior exponential smoothing explicit. -/
theorem greenReflectedCorrection_eq_product (c : ℝ) (n : ℕ) (t s : ℝ) :
    greenReflectedCorrection c n t s = greenModeReflection c n *
      greenDecayingMode c n t * greenDecayingMode c n s /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  have he : Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) =
      Real.exp (-(n : ℝ) * (t - Real.artanh c)) *
        Real.exp (-(n : ℝ) * (s - Real.artanh c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold greenReflectedCorrection
  rw [he, greenDecayingMode_formula, greenDecayingMode_formula]
  ring

/-- Direct remainder on the full left closed side; the expression is
smooth before restriction and includes the diagonal. -/
theorem greenDirectRemainder_left (n : ℕ) {t s : ℝ} (ht : t ≤ s) :
    greenDirectRemainder n t s = -Real.exp ((n : ℝ) * (t - s)) *
      ((n : ℝ) * (radialW s - radialW t) + 1 - radialW t * radialW s) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  unfold greenDirectRemainder
  rw [max_eq_right ht, min_eq_left ht, abs_of_nonpos (sub_nonpos.mpr ht)]
  rw [show -(n : ℝ) * -(t - s) = (n : ℝ) * (t - s) by ring]

theorem greenDirectRemainder_right (n : ℕ) {t s : ℝ} (ht : s ≤ t) :
    greenDirectRemainder n t s = -Real.exp (-(n : ℝ) * (t - s)) *
      ((n : ℝ) * (radialW t - radialW s) + 1 - radialW t * radialW s) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  unfold greenDirectRemainder
  rw [max_eq_left ht, min_eq_right ht, abs_of_nonneg (sub_nonneg.mpr ht)]

/-- The actual derivative formulas on both sides have the SAME diagonal
value. The signed difference, rather than separate O(1/n) estimates,
retains the cancellation needed for summable derivative control. -/
def greenDirectDerivative (n : ℕ) (t s : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * |t - s|) *
    ((n : ℝ) * ((n : ℝ) + (if t ≤ s then -radialW t else radialW t)) * (radialW t - radialW s) +
      radialW s * (1 - radialW t ^ 2)) /
    (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))


/-- The literal higher-frequency denominator dominates n cubed. -/
theorem greenHigher_denominator_ge_cube {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 3 ≤ 2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by linarith)
    (show 0 ≤ (n : ℝ) ^ 2 - 2 by nlinarith)]

/-- The source direct amplitude times its ACTUAL exponential is uniformly
bounded, even on or arbitrarily near the pole diagonal. -/
theorem greenDirect_damped_amplitude_bound {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    Real.exp (-(n : ℝ) * |t - s|) *
      |(n : ℝ) * (radialW (max t s) - radialW (min t s)) + 1 - radialW t * radialW s| ≤ 3 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) ≤ n := by linarith
  have hdiff : |radialW (max t s) - radialW (min t s)| ≤ |t - s| := by
    have hh := radialW_sub_abs_le (max t s) (min t s)
    simpa only [abs_of_nonneg (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs, abs_abs,
      abs_sub_comm s t] using hh
  have hprod : |radialW t * radialW s| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (radialW_abs_le_one t) (radialW_abs_le_one s)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hcross : |1 - radialW t * radialW s| ≤ 2 := by
    have hh := abs_sub (1 : ℝ) (radialW t * radialW s)
    rw [abs_one] at hh
    linarith
  have hA : |(n : ℝ) * (radialW (max t s) - radialW (min t s)) + 1 - radialW t * radialW s| ≤
      (n : ℝ) * |t - s| + 2 := by
    calc
      _ = |(n : ℝ) * (radialW (max t s) - radialW (min t s)) + (1 - radialW t * radialW s)| := by congr 1; ring
      _ ≤ |(n : ℝ) * (radialW (max t s) - radialW (min t s))| + |1 - radialW t * radialW s| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hnp]
        exact add_le_add (mul_le_mul_of_nonneg_left hdiff hnp) hcross
  have hEp : 0 ≤ Real.exp (-(n : ℝ) * |t - s|) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(n : ℝ) * |t - s|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnp) (abs_nonneg _))
  calc
    _ ≤ Real.exp (-(n : ℝ) * |t - s|) * ((n : ℝ) * |t - s| + 2) :=
      mul_le_mul_of_nonneg_left hA hEp
    _ = (n : ℝ) * |t - s| * Real.exp (-(n : ℝ) * |t - s|) +
        2 * Real.exp (-(n : ℝ) * |t - s|) := by ring
    _ ≤ 3 := by linarith [green_damped_displacement_bound (n : ℝ) |t - s|]

/-- Uniform cubic decay of the ACTUAL direct coefficient remainder. -/
theorem greenDirectRemainder_bound {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    |greenDirectRemainder n t s| ≤ 3 / (n : ℝ) ^ 3 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hden := greenHigher_denominator_ge_cube hn
  have hdp : 0 < 2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := lt_of_lt_of_le (pow_pos hnp 3) hden
  unfold greenDirectRemainder
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hdp]
  exact (div_le_div_of_nonneg_right (greenDirect_damped_amplitude_bound hn t s) hdp.le).trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hnp 3) hden)

/-- Multiplication by the angular frequency still leaves a summable square
majorant, on the whole two-coordinate domain. -/
theorem greenDirectRemainder_frequency_bound {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    (n : ℝ) * |greenDirectRemainder n t s| ≤ 3 / (n : ℝ) ^ 2 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  calc
    _ ≤ (n : ℝ) * (3 / (n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (greenDirectRemainder_bound hn t s) (by linarith)
    _ = _ := by field_simp


/-- The left derivative formula in its genuine smooth left reading. -/
theorem greenDirectDerivative_left (n : ℕ) {t s : ℝ} (ht : t ≤ s) :
    greenDirectDerivative n t s = Real.exp ((n : ℝ) * (t - s)) *
      ((n : ℝ) * ((n : ℝ) - radialW t) * (radialW t - radialW s) +
        radialW s * (1 - radialW t ^ 2)) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  unfold greenDirectDerivative
  rw [ite_eq_left ht, abs_of_nonpos (sub_nonpos.mpr ht),
    show -(n : ℝ) * -(t - s) = (n : ℝ) * (t - s) by ring]
  ring

theorem greenDirectDerivative_right (n : ℕ) {t s : ℝ} (ht : s ≤ t) :
    greenDirectDerivative n t s = Real.exp (-(n : ℝ) * (t - s)) *
      ((n : ℝ) * ((n : ℝ) + radialW t) * (radialW t - radialW s) +
        radialW s * (1 - radialW t ^ 2)) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  unfold greenDirectDerivative
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  by_cases hts : t ≤ s
  · have he := le_antisymm hts ht
    subst t
    simp only [le_refl, ite_true, sub_self, mul_zero, zero_add]
  · rw [ite_eq_right hts]

/-- ACTUAL one-sided derivative of the original direct remainder, including
the source point. Cancellation in the formula is derived by differentiation. -/
theorem greenDirectRemainder_hasDerivWithinAt_left (n : ℕ) (s : ℝ) {t : ℝ} (ht : t ≤ s) :
    HasDerivWithinAt (fun u => greenDirectRemainder n u s)
      (greenDirectDerivative n t s) (Iic s) t := by
  have hE := (((hasDerivAt_id t).sub_const s).const_mul (n : ℝ)).exp
  have hA := (((((radialW_derivative t).const_sub (radialW s)).const_mul (n : ℝ)).add_const 1).sub
    ((radialW_derivative t).mul_const (radialW s)))
  have hh := (hE.neg.mul hA).div_const (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))
  have hD : HasDerivAt (fun u => -Real.exp ((n : ℝ) * (u - s)) *
      ((n : ℝ) * (radialW s - radialW u) + 1 - radialW u * radialW s) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) (greenDirectDerivative n t s) t := by
    rw [greenDirectDerivative_left n ht]
    convert hh using 1 <;> first | rfl |
      (simp only [id_eq, Pi.sub_apply, Pi.neg_apply]; ring)
  apply hD.hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  exact greenDirectRemainder_left n hu

theorem greenDirectRemainder_hasDerivWithinAt_right (n : ℕ) (s : ℝ) {t : ℝ} (ht : s ≤ t) :
    HasDerivWithinAt (fun u => greenDirectRemainder n u s)
      (greenDirectDerivative n t s) (Ici s) t := by
  have hE := (((hasDerivAt_id t).sub_const s).const_mul (-(n : ℝ))).exp
  have hA := (((((radialW_derivative t).sub_const (radialW s)).const_mul (n : ℝ)).add_const 1).sub
    ((radialW_derivative t).mul_const (radialW s)))
  have hh := (hE.neg.mul hA).div_const (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))
  have hD : HasDerivAt (fun u => -Real.exp (-(n : ℝ) * (u - s)) *
      ((n : ℝ) * (radialW u - radialW s) + 1 - radialW u * radialW s) /
        (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) (greenDirectDerivative n t s) t := by
    rw [greenDirectDerivative_right n ht]
    convert hh using 1 <;> first | rfl |
      (simp only [id_eq, Pi.sub_apply, Pi.neg_apply]; ring)
  apply hD.hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  exact greenDirectRemainder_right n hu

/-- ACTUAL differentiability THROUGH the pole, on the entire radial line.
The true left/right derivatives match, not just their formal expressions. -/
theorem greenDirectRemainder_hasDerivAt (n : ℕ) (s t : ℝ) :
    HasDerivAt (fun u => greenDirectRemainder n u s) (greenDirectDerivative n t s) t := by
  rcases lt_trichotomy t s with ht | ht | ht
  · exact (greenDirectRemainder_hasDerivWithinAt_left n s ht.le).hasDerivAt (Iic_mem_nhds ht)
  · subst t
    have hh := (greenDirectRemainder_hasDerivWithinAt_left n s le_rfl).union
      (greenDirectRemainder_hasDerivWithinAt_right n s le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hh
  · exact (greenDirectRemainder_hasDerivWithinAt_right n s ht.le).hasDerivAt (Ici_mem_nhds ht)


/-- Uniform square decay of the ACTUAL direct derivative, including at the
source diagonal. The exponential absorbs the signed radial difference. -/
theorem greenDirectDerivative_bound {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    |greenDirectDerivative n t s| ≤ 3 / (n : ℝ) ^ 2 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hnp.ne'
  have hv : |(if t ≤ s then -radialW t else radialW t)| ≤ 1 := by
    split_ifs <;> simpa only [abs_neg] using radialW_abs_le_one t
  have hfac : |(n : ℝ) + (if t ≤ s then -radialW t else radialW t)| ≤ 2 * (n : ℝ) := by
    have hh := abs_add_le (n : ℝ) (if t ≤ s then -radialW t else radialW t)
    rw [abs_of_pos hnp] at hh
    linarith
  have hw := abs_le.mp (radialW_abs_le_one t)
  have hp0 : 0 ≤ 1 - radialW t ^ 2 := by nlinarith
  have hpot : |1 - radialW t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg hp0]
    nlinarith [sq_nonneg (radialW t)]
  have hprod : |radialW s * (1 - radialW t ^ 2)| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (radialW_abs_le_one s) hpot (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hmain : |(n : ℝ) * ((n : ℝ) + (if t ≤ s then -radialW t else radialW t)) *
      (radialW t - radialW s)| ≤ 2 * (n : ℝ) ^ 2 * |t - s| := by
    rw [abs_mul, abs_mul, abs_of_pos hnp]
    calc
      _ ≤ ((n : ℝ) * (2 * (n : ℝ))) * |t - s| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac hnp.le) (radialW_sub_abs_le t s)
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hAmp : |(n : ℝ) * ((n : ℝ) + (if t ≤ s then -radialW t else radialW t)) *
      (radialW t - radialW s) + radialW s * (1 - radialW t ^ 2)| ≤
      2 * (n : ℝ) ^ 2 * |t - s| + 1 :=
    (abs_add_le _ _).trans (add_le_add hmain hprod)
  have hEp : 0 ≤ Real.exp (-(n : ℝ) * |t - s|) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(n : ℝ) * |t - s|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnp.le) (abs_nonneg _))
  have hweighted : Real.exp (-(n : ℝ) * |t - s|) *
      |(n : ℝ) * ((n : ℝ) + (if t ≤ s then -radialW t else radialW t)) *
        (radialW t - radialW s) + radialW s * (1 - radialW t ^ 2)| ≤ 3 * (n : ℝ) := by
    calc
      _ ≤ Real.exp (-(n : ℝ) * |t - s|) * (2 * (n : ℝ) ^ 2 * |t - s| + 1) :=
        mul_le_mul_of_nonneg_left hAmp hEp
      _ = 2 * (n : ℝ) * ((n : ℝ) * |t - s| * Real.exp (-(n : ℝ) * |t - s|)) +
          Real.exp (-(n : ℝ) * |t - s|) := by ring
      _ ≤ 3 * (n : ℝ) := by
        have hh := mul_le_mul_of_nonneg_left (green_damped_displacement_bound (n : ℝ) |t - s|)
          (show 0 ≤ 2 * (n : ℝ) by positivity)
        nlinarith
  have hden := greenHigher_denominator_ge_cube hn
  have hdp : 0 < 2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := lt_of_lt_of_le (pow_pos hnp 3) hden
  unfold greenDirectDerivative
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hdp]
  calc
    _ ≤ (3 * (n : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) := div_le_div_of_nonneg_right hweighted hdp.le
    _ ≤ (3 * (n : ℝ)) / (n : ℝ) ^ 3 := div_le_div_of_nonneg_left (by positivity) (pow_pos hnp 3) hden
    _ = _ := by field_simp


/-- The actual derivative is continuous across the diagonal: the branch
change multiplies a difference that VANISHES there. -/
theorem greenDirectDerivative_continuous (n : ℕ) (s : ℝ) :
    Continuous (fun t => greenDirectDerivative n t s) := by
  let L : ℝ → ℝ := fun t => Real.exp (-(n : ℝ) * |t - s|) *
    ((n : ℝ) * ((n : ℝ) - radialW t) * (radialW t - radialW s) + radialW s * (1 - radialW t ^ 2)) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))
  let R : ℝ → ℝ := fun t => Real.exp (-(n : ℝ) * |t - s|) *
    ((n : ℝ) * ((n : ℝ) + radialW t) * (radialW t - radialW s) + radialW s * (1 - radialW t ^ 2)) /
      (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hR : Continuous R := by dsimp [R]; fun_prop
  have he : (fun t => greenDirectDerivative n t s) = (fun t => if t ≤ s then L t else R t) := by
    funext t
    unfold greenDirectDerivative
    split_ifs <;> simp only [L, R, sub_eq_add_neg]
  rw [he]
  apply continuous_if_le continuous_id continuous_const hL.continuousOn hR.continuousOn
  intro t ht
  change t = s at ht
  subst t
  simp only [L, R, sub_self, mul_zero, zero_add]

/-- Each actual direct remainder is C1 on the entire radial line. -/
theorem greenDirectRemainder_contDiff_one (n : ℕ) (s : ℝ) :
    ContDiff ℝ 1 (fun t => greenDirectRemainder n t s) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (greenDirectRemainder_hasDerivAt n s t).differentiableAt, ?_⟩
  have he : deriv (fun t => greenDirectRemainder n t s) = (fun t => greenDirectDerivative n t s) :=
    funext (fun t => (greenDirectRemainder_hasDerivAt n s t).deriv)
  rw [he]
  exact greenDirectDerivative_continuous n s

end SteklovLean.Realization.Finite


