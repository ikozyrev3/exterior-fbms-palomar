module

public import SteklovLean.Realization.Analytic.FilledFirstGreenBranches
public import SteklovLean.Realization.Analytic.FilledFirstPrimitiveSolution

@[expose] public section

/-! Literal complete first-mode Green kernel and its justified finite/tail
representation under explicit integrability obligations. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

def filledFirstGreen (c a t s : ℝ) : ℝ :=
  -filledFirstRobin c a (min t s)*firstField (max t s)/filledFirstDenominator c a

theorem filledFirstGreen_symm (c a t s : ℝ) : filledFirstGreen c a t s=filledFirstGreen c a s t := by
  simp only [filledFirstGreen,min_comm,max_comm]

theorem filledFirstGreen_eq_left {t s : ℝ} (ht : t≤s) (c a : ℝ) :
    filledFirstGreen c a t s=filledFirstGreenLeft c a s t := by
  rw [filledFirstGreen,min_eq_left ht,max_eq_right ht]
  unfold filledFirstGreenLeft
  ring

theorem filledFirstGreen_eq_right {t s : ℝ} (ht : s≤t) (c a : ℝ) :
    filledFirstGreen c a t s=filledFirstGreenRight c a s t := by
  rw [filledFirstGreen,min_eq_right ht,max_eq_left ht]
  unfold filledFirstGreenRight
  ring

theorem continuous_filledFirstGreen (c a s : ℝ) : Continuous (fun t => filledFirstGreen c a t s) := by
  exact (((continuous_filledFirstRobin c a).comp (continuous_id.min continuous_const)).neg.mul
    (continuous_filledFirstDecaying.comp (continuous_id.max continuous_const))).div_const _

def filledFirstPotential (c a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi a, filledFirstGreen c a t s*q s

theorem filledFirstPotential_eq_primitive {c a t : ℝ} (htt : a≤t) {q : ℝ → ℝ}
    (hG : IntegrableOn (fun s => filledFirstGreen c a t s*q s) (Ioi a))
    (hY : IntegrableOn (fun s => firstField s*q s) (Ioi a)) :
    filledFirstPotential c a q t=
      filledFirstPrimitiveSolution c a (∫ s : ℝ in Ioi a, firstField s*q s) q t := by
  have hsplit := intervalIntegral.integral_interval_add_Ioi hG (hG.mono_set (Ioi_subset_Ioi htt))
  have hfinite : (∫ s in a..t, filledFirstGreen c a t s*q s)=
      (-firstField t/filledFirstDenominator c a)*(∫ s in a..t, filledFirstRobin c a s*q s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s∈Icc a t := by simpa only [uIcc_of_le htt] using hs
    dsimp only
    rw [filledFirstGreen_eq_right hs'.2]
    unfold filledFirstGreenRight
    ring
  have htail : (∫ s : ℝ in Ioi t, filledFirstGreen c a t s*q s)=
      (-filledFirstRobin c a t/filledFirstDenominator c a)*(∫ s : ℝ in Ioi t, firstField s*q s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [filledFirstGreen_eq_left hs.le]
    unfold filledFirstGreenLeft
    ring
  have hYsplit := intervalIntegral.integral_interval_add_Ioi hY (hY.mono_set (Ioi_subset_Ioi htt))
  have hYtail : (∫ s : ℝ in Ioi t, firstField s*q s)=
      (∫ s : ℝ in Ioi a, firstField s*q s)-∫ s in a..t, firstField s*q s := by linarith only [hYsplit]
  unfold filledFirstPotential
  rw [← hsplit,hfinite,htail,hYtail]
  unfold filledFirstPrimitiveSolution
  ring

end Steklov.Realization.Analytic
