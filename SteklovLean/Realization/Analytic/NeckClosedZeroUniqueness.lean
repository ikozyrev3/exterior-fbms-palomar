module

public import SteklovLean.Realization.Analytic.NeckClosedFirstUniqueness

@[expose] public section

/-! Zero-mode uniqueness using only actual interior derivatives and waist data. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Set

theorem closed_zero_homogeneous_representation {S : ℝ} (hS : 0 ≤ S)
    {F G H : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t)
    (heq : ∀ t ∈ Ioo (-S) S, H t + 2 * neckPotential t * F t = 0)
    {t : ℝ} (ht : t ∈ Icc (-S) S) :
    F t = G 0 * zeroField t - F 0 * sharpField t := by
  have hz : Continuous zeroField := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_zeroField x).continuousAt
  have hp : Continuous neckPotential := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_neckPotential x).continuousAt
  have hs : Continuous sharpField := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_sharpField x).continuousAt
  have hsd : Continuous sharpDerivative := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_sharpDerivative x).continuousAt
  have hA := constant_on_neck_of_interior hS ((hsd.mul hF).sub (hs.mul hG)) (t := t) (by
    intro x hx
    apply (((hasDerivAt_sharpDerivative x).mul (hdF x hx)).sub
      ((hasDerivAt_sharpField x).mul (hdG x hx))).congr_deriv
    have he := congrArg (fun v : ℝ => v * sharpField x) (heq x hx)
    nlinarith only [he]) ht
  have hB := constant_on_neck_of_interior hS ((hp.mul hF).sub (hz.mul hG)) (t := t) (by
    intro x hx
    apply (((hasDerivAt_neckPotential x).mul (hdF x hx)).sub
      ((hasDerivAt_zeroField x).mul (hdG x hx))).congr_deriv
    have he := congrArg (fun v : ℝ => v * zeroField x) (heq x hx)
    nlinarith only [he]) ht
  simp only [Pi.sub_apply, Pi.mul_apply] at hA hB
  have hA0 : sharpDerivative 0 * F 0 - sharpField 0 * G 0 = G 0 := by
    simp [sharpDerivative, sharpField, zeroField, neckPotential]
  have hB0 : neckPotential 0 * F 0 - zeroField 0 * G 0 = F 0 := by
    simp [neckPotential, zeroField]
  rw [hA0] at hA
  rw [hB0] at hB
  have hAZ := congrArg (fun x : ℝ => x * zeroField t) hA
  have hBS := congrArg (fun x : ℝ => x * sharpField t) hB
  have hw := congrArg (fun x : ℝ => x * F t) (zero_wronskian t)
  nlinarith only [hAZ, hBS, hw]

theorem closed_zero_zero_of_zero_waist {S : ℝ} (hS : 0 ≤ S)
    {F G H : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t)
    (heq : ∀ t ∈ Ioo (-S) S, H t + 2 * neckPotential t * F t = 0)
    (hf : F 0 = 0) (hg : G 0 = 0) : ∀ t ∈ Icc (-S) S, F t = 0 := by
  intro t ht
  rw [closed_zero_homogeneous_representation hS hF hG hdF hdG heq ht, hf, hg]
  ring

end Steklov.Realization.Analytic.Neck
