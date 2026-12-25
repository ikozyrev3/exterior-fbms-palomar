module

public import SteklovLean.Realization.Analytic.NeckHigherODE

@[expose] public section

/-! Actual nonzero radial modes for the filled end, TeX lines 432--437.
These are direct computations from explicit formulas. They do not construct the Robin Green inverse or sum Fourier modes. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledModeDenominator (k c d : ℝ) : ℝ := k^2+2*c*k-d

def filledModeReflection (k c d : ℝ) : ℝ :=
  (k^2-2*c*k-d)/filledModeDenominator k c d

def filledModeDecaying (k a t : ℝ) : ℝ := Real.exp (k*a)*modeDecaying k t

def filledModeDecayingDerivative (k a t : ℝ) : ℝ :=
  Real.exp (k*a)*modeDecayingDerivative k t

theorem filledModeDecaying_eq (k a t : ℝ) :
    filledModeDecaying k a t=Real.exp (-k*(t-a))*(k+zeroField t) := by
  unfold filledModeDecaying
  rw [modeDecaying_eq,← mul_assoc,← Real.exp_add]
  congr 1
  congr 1
  ring

theorem hasDerivAt_filledModeDecaying (k a t : ℝ) :
    HasDerivAt (filledModeDecaying k a) (filledModeDecayingDerivative k a t) t :=
  (hasDerivAt_modeDecaying k t).const_mul (Real.exp (k*a))

theorem hasDerivAt_filledModeDecayingDerivative (k a t : ℝ) :
    HasDerivAt (filledModeDecayingDerivative k a)
      ((k^2-2*neckPotential t)*filledModeDecaying k a t) t := by
  apply ((hasDerivAt_modeDecayingDerivative k t).const_mul (Real.exp (k*a))).congr_deriv
  unfold filledModeDecaying
  ring


theorem filledModeDecayingDerivative_eq (k a t : ℝ) :
    filledModeDecayingDerivative k a t=
      Real.exp (-k*(t-a))*(neckPotential t-k*(k+zeroField t)) := by
  unfold filledModeDecayingDerivative modeDecayingDerivative modeGrowingDerivative
  have he : Real.exp (k*a)*Real.exp (-k*t)=Real.exp (-k*(t-a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [neg_mul] at he ⊢
  nlinarith only [congrArg (fun z : ℝ => z*(neckPotential t-k*(k+zeroField t))) he]

theorem filledModeDecaying_robin {c d a : ℝ} (hw : zeroField a=c)
    (hd : d=1-2*c^2) (k : ℝ) :
    deriv (filledModeDecaying k a) a-c*filledModeDecaying k a a =
      -filledModeDenominator k c d := by
  rw [(hasDerivAt_filledModeDecaying k a a).deriv,filledModeDecayingDerivative_eq,
    filledModeDecaying_eq]
  simp only [sub_self,mul_zero,Real.exp_zero,one_mul]
  unfold neckPotential filledModeDenominator
  rw [hw,hd]
  ring

theorem filledModeDenominator_lower {k c d : ℝ} (hk : 1≤k) (hc : 1/2≤c) (hd : d≤1/2) :
    k^2≤filledModeDenominator k c d := by
  unfold filledModeDenominator
  have hm := mul_le_mul_of_nonneg_right hc (show 0≤k by linarith)
  nlinarith only [hm,hk,hd]

theorem filledModeDenominator_pos {k c d : ℝ} (hk : 1≤k) (hc : 1/2≤c) (hd : d≤1/2) :
    0<filledModeDenominator k c d :=
  (sq_pos_of_pos (show 0<k by linarith)).trans_le (filledModeDenominator_lower hk hc hd)

theorem abs_filledModeReflection_le_one {k c d : ℝ} (hk : 1≤k) (hc : 1/2≤c) (hd : d≤1/2) :
    |filledModeReflection k c d|≤1 := by
  have hp := filledModeDenominator_pos hk hc hd
  unfold filledModeReflection
  rw [abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [one_mul,abs_le]
  unfold filledModeDenominator
  have hm : 0≤c*k := mul_nonneg (by linarith) (by linarith)
  have hs : 1≤k^2 := by nlinarith only [hk,sq_nonneg (k-1)]
  constructor <;> nlinarith only [hm,hs,hd]

theorem abs_filledModeDecaying_bound {k : ℝ} (hk : 1≤k) (a t : ℝ) :
    |filledModeDecaying k a t|≤(k+1)*Real.exp (-k*(t-a)) := by
  rw [filledModeDecaying_eq,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hw : |zeroField t|≤1 := (Real.abs_tanh_lt_one t).le
  have hs := abs_add_le k (zeroField t)
  rw [abs_of_pos (by linarith : 0<k)] at hs
  have h := mul_le_mul_of_nonneg_left (show |k+zeroField t|≤k+1 by linarith only [hs,hw])
    (Real.exp_pos (-k*(t-a))).le
  nlinarith only [h]


end Steklov.Realization.Analytic
