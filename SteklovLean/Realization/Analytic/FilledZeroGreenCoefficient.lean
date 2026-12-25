module

public import SteklovLean.Realization.Analytic.FilledZeroGreenBranches
public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! Literal full zero Green coefficient and its single-pole bound.
The regular part grows only with min(t,s)-a, not with d^-1 times that distance. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledZeroGreen (c d a t s : ℝ) : ℝ :=
  filledRadialField c d a (min t s)*zeroField (max t s)/d

theorem filledZeroGreen_symm (c d a t s : ℝ) :
    filledZeroGreen c d a t s=filledZeroGreen c d a s t := by
  simp only [filledZeroGreen,min_comm,max_comm]

theorem filledZeroGreen_eq_left {t s : ℝ} (ht : t≤s) (c d a : ℝ) :
    filledZeroGreen c d a t s=filledZeroGreenLeft c d a s t := by
  simp only [filledZeroGreen,filledZeroGreenLeft,min_eq_left ht,max_eq_right ht]

theorem filledZeroGreen_eq_right {t s : ℝ} (ht : s≤t) (c d a : ℝ) :
    filledZeroGreen c d a t s=filledZeroGreenRight c d a s t := by
  simp only [filledZeroGreen,filledZeroGreenRight,min_eq_right ht,max_eq_left ht]

/-- The bound for either sign of `d`, with the single pole `1/|d|`. -/
theorem filledRadialField_nonzero_pole_bound {c d a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ht : a≤t) :
    |filledRadialField c d a t/d|≤1+2/|d|+(t-a) := by
  have he := filledRadialField_div_shift (c := c) (d := d) hd a (t-a)
  rw [add_sub_cancel] at he
  rw [he]
  have hcoef : |2*c/d|≤2/|d| := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg d)
  have hs : |2*c/d-(t-a)|≤2/|d|+(t-a) :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sub_nonneg.mpr ht)]; linarith only [hcoef])
  have hw : |Real.tanh t|≤1 := (Real.abs_tanh_lt_one t).le
  have hm := mul_le_mul hs hw (abs_nonneg _) (by positivity : 0≤2/|d|+(t-a))
  have htri := abs_add_le (1 : ℝ) ((2*c/d-(t-a))*Real.tanh t)
  rw [abs_one,abs_mul] at htri
  nlinarith only [htri,hm]


theorem abs_filledZeroGreen_nonzero_pole_bound {c d a t s : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ht : a≤t) (hs : a≤s) :
    |filledZeroGreen c d a t s|≤1+2/|d|+(min t s-a) := by
  have hmin : a≤min t s := le_min ht hs
  have h := filledRadialField_nonzero_pole_bound hd hc hmin
  have hw : |zeroField (max t s)|≤1 := abs_zeroField_le _
  have hm := mul_le_mul h hw (abs_nonneg _) (by positivity : 0≤1+2/|d|+(min t s-a))
  have he : filledZeroGreen c d a t s=(filledRadialField c d a (min t s)/d)*zeroField (max t s) := by
    unfold filledZeroGreen
    ring
  rw [he,abs_mul]
  simpa only [mul_one] using hm


end Steklov.Realization.Analytic
