module

public import SteklovLean.Realization.Analytic.FilledDoublingCollarLogRadius

@[expose] public section

/-! The complete actual filled end lies outside the unit Euclidean ball. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingRadiusSq_ge_one {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : 1≤filledDoublingRadiusSq d t := by
  have hc := (filledDoublingC_pos hd).le
  have hl := filledDoublingScale_lower hd0 hd ht
  have hr : 0≤1-(filledDoublingC d)^2 := by rw [filledDoublingC_sq hd]; linarith [hd0.lower]
  have hz : Real.sqrt (1-(filledDoublingC d)^2)≤filledDoublingHeight d t := by
    unfold filledDoublingHeight
    exact le_add_of_nonneg_right (mul_nonneg (filledDoublingWaist_pos hd0 hd).le (sub_nonneg.mpr ht))
  have hlsq := (sq_le_sq₀ hc (hc.trans hl)).mpr hl
  have hzsq := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hz)).mpr hz
  rw [Real.sq_sqrt hr] at hzsq
  unfold filledDoublingRadiusSq
  linarith

theorem filledDoublingNativeImmersion_norm_ge_one {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) (θ : ℝ) :
    1≤‖(filledDoublingNativeImmersion hd0 hd).toFun (t,θ)‖ := by
  have hs := filledDoublingRadiusSq_ge_one hd0 hd ht
  rw [← filledDoublingNativeImmersion_norm_sq hd0 hd t θ] at hs
  nlinarith only [hs,norm_nonneg ((filledDoublingNativeImmersion hd0 hd).toFun (t,θ))]


end Steklov.Realization.Analytic
