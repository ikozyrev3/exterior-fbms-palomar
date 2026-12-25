module

public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! Actual homogeneous zero-mode field with arbitrary two Cauchy waist data. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Set

def zeroGaugeValue (a b t : ℝ) : ℝ := b * zeroField t - a * sharpField t

def zeroGaugeFirst (a b t : ℝ) : ℝ := b * neckPotential t - a * sharpDerivative t

def zeroGaugeSecond (a b t : ℝ) : ℝ := -2 * neckPotential t * zeroGaugeValue a b t

def zeroGaugeThird (a b t : ℝ) : ℝ :=
  4 * zeroField t * neckPotential t * zeroGaugeValue a b t - 2 * neckPotential t * zeroGaugeFirst a b t

theorem hasDerivAt_zeroGaugeValue (a b t : ℝ) : HasDerivAt (zeroGaugeValue a b) (zeroGaugeFirst a b t) t :=
  ((hasDerivAt_zeroField t).const_mul b).sub ((hasDerivAt_sharpField t).const_mul a)

theorem hasDerivAt_zeroGaugeFirst (a b t : ℝ) : HasDerivAt (zeroGaugeFirst a b) (zeroGaugeSecond a b t) t := by
  apply (((hasDerivAt_neckPotential t).const_mul b).sub
    ((hasDerivAt_sharpDerivative t).const_mul a)).congr_deriv
  dsimp [zeroGaugeSecond,zeroGaugeValue]
  ring

theorem hasDerivAt_zeroGaugeSecond (a b t : ℝ) : HasDerivAt (zeroGaugeSecond a b) (zeroGaugeThird a b t) t := by
  apply (((hasDerivAt_neckPotential t).const_mul (-2)).mul (hasDerivAt_zeroGaugeValue a b t)).congr_deriv
  dsimp [zeroGaugeThird]
  ring

theorem zeroGaugeValue_waist (a b : ℝ) : zeroGaugeValue a b 0 = a := by
  simp [zeroGaugeValue,zeroField,sharpField]

theorem zeroGaugeFirst_waist (a b : ℝ) : zeroGaugeFirst a b 0 = b := by
  simp [zeroGaugeFirst,zeroField,neckPotential,sharpDerivative]

theorem zeroGauge_first_two_bounds {S : ℝ} (hS : 0 ≤ S) (a b : ℝ) (t : Icc (-S) S) :
    |zeroGaugeValue a b t.val| ≤ (1+S) * (|a|+|b|) ∧
    |zeroGaugeFirst a b t.val| ≤ (1+S) * (|a|+|b|) := by
  have hz := abs_zeroField_le t.val
  have hp := abs_neckPotential_le t.val
  have hs := (abs_sharpField_le t.val).trans (add_le_add (abs_le.mpr t.property) (le_refl 1))
  have hd := (abs_sharpDerivative_le t.val).trans (add_le_add (le_refl 1) (abs_le.mpr t.property))
  constructor
  · apply (abs_sub (b * zeroField t.val) (a * sharpField t.val)).trans
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hz (abs_nonneg b)
    have h2 := mul_le_mul_of_nonneg_left hs (abs_nonneg a)
    nlinarith [mul_nonneg hS (abs_nonneg b)]
  · apply (abs_sub (b * neckPotential t.val) (a * sharpDerivative t.val)).trans
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hp (abs_nonneg b)
    have h2 := mul_le_mul_of_nonneg_left hd (abs_nonneg a)
    nlinarith [mul_nonneg hS (abs_nonneg b)]

theorem zeroGauge_last_two_bounds {S : ℝ} (hS : 0 ≤ S) (a b : ℝ) (t : Icc (-S) S) :
    |zeroGaugeSecond a b t.val| ≤ 2 * ((1+S) * (|a|+|b|)) ∧
    |zeroGaugeThird a b t.val| ≤ 6 * ((1+S) * (|a|+|b|)) := by
  have h0 := (zeroGauge_first_two_bounds hS a b t).1
  have h1 := (zeroGauge_first_two_bounds hS a b t).2
  have hp := abs_neckPotential_le t.val
  have hz := abs_zeroField_le t.val
  have hp0 := mul_le_mul hp h0 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hp1 := mul_le_mul hp h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [one_mul] at hp0 hp1
  constructor
  · dsimp [zeroGaugeSecond]
    rw [abs_mul,abs_mul]
    norm_num only [abs_of_neg (by norm_num : (-2 : ℝ) < 0),neg_neg]
    nlinarith only [hp0]
  · apply (abs_sub (4 * zeroField t.val * neckPotential t.val * zeroGaugeValue a b t.val)
      (2 * neckPotential t.val * zeroGaugeFirst a b t.val)).trans
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_right hz (mul_nonneg (abs_nonneg (neckPotential t.val)) (abs_nonneg (zeroGaugeValue a b t.val)))
    nlinarith only [hp0,hp1,h]

def zeroGaugeProfile (a b : ℝ) (j : Fin 3) : C(ℝ,ℝ) :=
  if j = 0 then ⟨zeroGaugeValue a b,continuous_iff_continuousAt.mpr fun t => (hasDerivAt_zeroGaugeValue a b t).continuousAt⟩
  else if j = 1 then ⟨zeroGaugeFirst a b,continuous_iff_continuousAt.mpr fun t => (hasDerivAt_zeroGaugeFirst a b t).continuousAt⟩
  else ⟨zeroGaugeSecond a b,continuous_iff_continuousAt.mpr fun t => (hasDerivAt_zeroGaugeSecond a b t).continuousAt⟩

def zeroGaugeNext (a b : ℝ) (j : Fin 3) : ℝ → ℝ :=
  if j = 0 then zeroGaugeFirst a b else if j = 1 then zeroGaugeSecond a b else zeroGaugeThird a b

theorem hasDerivAt_zeroGaugeProfile (a b : ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (zeroGaugeProfile a b j) (zeroGaugeNext a b j t) t := by
  fin_cases j
  · exact hasDerivAt_zeroGaugeValue a b t
  · exact hasDerivAt_zeroGaugeFirst a b t
  · exact hasDerivAt_zeroGaugeSecond a b t

theorem zeroGaugeProfile_pair_bound {S : ℝ} (hS : 0 ≤ S) (a b : ℝ) (j : Fin 3) (t : Icc (-S) S) :
    |zeroGaugeProfile a b j t.val| + |zeroGaugeNext a b j t.val| ≤ 8 * (1+S) * (|a|+|b|) := by
  obtain ⟨h0,h1⟩ := zeroGauge_first_two_bounds hS a b t
  obtain ⟨h2,h3⟩ := zeroGauge_last_two_bounds hS a b t
  have hm : 0 ≤ (1+S) * (|a|+|b|) := by positivity
  fin_cases j
  · change |zeroGaugeValue a b t.val| + |zeroGaugeFirst a b t.val| ≤ _
    nlinarith only [h0,h1,hm]
  · change |zeroGaugeFirst a b t.val| + |zeroGaugeSecond a b t.val| ≤ _
    nlinarith only [h1,h2,hm]
  · change |zeroGaugeSecond a b t.val| + |zeroGaugeThird a b t.val| ≤ _
    nlinarith only [h2,h3]

end Steklov.Realization.Analytic.Neck
