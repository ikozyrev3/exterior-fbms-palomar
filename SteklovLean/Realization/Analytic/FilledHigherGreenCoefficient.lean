module

public import SteklovLean.Realization.Analytic.FilledHigherGreenBranches

@[expose] public section

/-! The literal higher-mode Green coefficient from the pinned article,
its relation to the proved branches and its uniform O(1/k) envelope. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledHigherGreen (k c d a t s : ℝ) : ℝ :=
  -(Real.exp (-k*|t-s|)*(k-zeroField (min t s))*(k+zeroField (max t s))+
    filledModeReflection k c d*Real.exp (-k*(t+s-2*a))*(k+zeroField t)*(k+zeroField s))/(2*k*(k^2-1))

theorem filledHigherGreen_symm (k c d a t s : ℝ) :
    filledHigherGreen k c d a t s=filledHigherGreen k c d a s t := by
  unfold filledHigherGreen
  rw [abs_sub_comm,min_comm,max_comm]
  congr 1 <;> ring

theorem filledModeGrowing_eq (k a t : ℝ) :
    filledModeGrowing k a t=Real.exp (k*(t-a))*(k-zeroField t) := by
  unfold filledModeGrowing modeGrowing
  rw [← mul_assoc,← Real.exp_add]
  congr 1
  congr 1
  ring

theorem filledHigherGreen_eq_left {t s : ℝ} (ht : t≤s) (k c d a : ℝ) :
    filledHigherGreen k c d a t s=filledHigherGreenLeft k c d a s t := by
  have h1 : Real.exp (k*(t-a))*Real.exp (-k*(s-a))=Real.exp (-k*|t-s|) := by
    rw [← Real.exp_add,abs_of_nonpos (sub_nonpos.mpr ht)]
    congr 1
    ring
  have h2 : Real.exp (-k*(t-a))*Real.exp (-k*(s-a))=Real.exp (-k*(t+s-2*a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold filledHigherGreen filledHigherGreenLeft filledModeRobin
  rw [min_eq_left ht,max_eq_right ht,filledModeGrowing_eq,filledModeDecaying_eq,
    filledModeDecaying_eq,← h1,← h2]
  ring

theorem filledHigherGreen_eq_right {t s : ℝ} (ht : s≤t) (k c d a : ℝ) :
    filledHigherGreen k c d a t s=filledHigherGreenRight k c d a s t := by
  rw [filledHigherGreen_symm,filledHigherGreen_eq_left ht]
  unfold filledHigherGreenLeft filledHigherGreenRight
  ring

theorem continuous_filledHigherGreen (k c d a s : ℝ) :
    Continuous (fun t => filledHigherGreen k c d a t s) := by
  have hz : Continuous zeroField := continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_zeroField t).continuousAt)
  unfold filledHigherGreen
  fun_prop

theorem filledMode_abs_factors {k : ℝ} (hk : 0≤k) (t : ℝ) :
    |k-zeroField t|≤k+1 ∧ |k+zeroField t|≤k+1 := by
  have hw : |zeroField t|≤1 := (Real.abs_tanh_lt_one t).le
  constructor
  · exact (abs_sub _ _).trans (by rw [abs_of_nonneg hk]; linarith only [hw])
  · exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hk]; linarith only [hw])

theorem abs_filledHigherGreen_bound {k c d : ℝ} (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2)
    (a t s : ℝ) :
    |filledHigherGreen k c d a t s| ≤
      (2/k)*(Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a))) := by
  have hk0 : 0<k := by linarith
  have hD : 0<2*k*(k^2-1) := by
    have hs : 0<k^2-1 := by nlinarith only [hk,sq_nonneg (k-2)]
    positivity
  have hR := abs_filledModeReflection_le_one (show 1≤k by linarith) hc hd
  have h1 := mul_le_mul (filledMode_abs_factors hk0.le (min t s)).1
    (filledMode_abs_factors hk0.le (max t s)).2 (abs_nonneg _) (by positivity : 0≤k+1)
  have h2 := mul_le_mul (filledMode_abs_factors hk0.le t).2
    (filledMode_abs_factors hk0.le s).2 (abs_nonneg _) (by positivity : 0≤k+1)
  have h2' := mul_le_mul hR h2 (by positivity) zero_le_one
  have hn := abs_add_le
    (Real.exp (-k*|t-s|)*(k-zeroField (min t s))*(k+zeroField (max t s)))
    (filledModeReflection k c d*Real.exp (-k*(t+s-2*a))*(k+zeroField t)*(k+zeroField s))
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)] at hn
  have hnum : |Real.exp (-k*|t-s|)*(k-zeroField (min t s))*(k+zeroField (max t s))+
      filledModeReflection k c d*Real.exp (-k*(t+s-2*a))*(k+zeroField t)*(k+zeroField s)| ≤
      (Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))*(k+1)^2 := by
    nlinarith only [hn,mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-k*|t-s|)).le,
      mul_le_mul_of_nonneg_left h2' (Real.exp_pos (-k*(t+s-2*a))).le]
  have hpoly : (k+1)^2≤4*(k^2-1) := by nlinarith only [hk,sq_nonneg (k-2)]
  have hm := mul_le_mul_of_nonneg_left hpoly
    (show 0≤Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)) by positivity)
  unfold filledHigherGreen
  rw [abs_div,abs_neg,abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  have he : (2/k)*(Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))*(2*k*(k^2-1)) =
      (Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))*(4*(k^2-1)) := by
    field_simp
    ring
  rw [he]
  exact hnum.trans hm


end Steklov.Realization.Analytic
