module

public import SteklovLean.Realization.Analytic.FilledPhysicalPatchRadius
public import SteklovLean.Realization.Analytic.FilledReflectedPatchEstimate

@[expose] public section

/-! Receiving physical chart and radius are independent of source chart.
A genuine native all-strip estimate gives physical C2,alpha control at
any receiving scale 0<S<=R, with the actual receiving scale retained. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalScaledPatchC2Norm_of_folded_global_strip {d k R S b B ℓ : ℝ} {α : ℝ≥0}
    (hk : 0<k) (hklo : 1/2≤k) (hS : 0<S) (hSR : S≤R) (hα1 : (α : ℝ)≤1)
    (base : ℝ×ℝ) (Z : Set (filledDoublingComplexEndDomain d k base))
    (E : FilledC2HolderJet (filledDoublingA d) α)
    (hZ : ∀ z∈Z, (filledShiftedFold (filledDoublingA d) ℓ (filledDoublingPhysicalEndCylinderMap d k base z)).1.val≤b)
    (hstrip : ∀ D : Set (FilledCylinder (filledDoublingA d)),
      (∀ p∈D, (filledShiftedFold (filledDoublingA d) ℓ p).1.val≤b) → ∀ h : ℝ, 0<h → h≤R/4 → filledScaledPatchC2Norm h D E≤B) :
    filledPhysicalScaledPatchC2Norm d hk base S Z E≤512*B := by
  let h := S/(8*k)
  have hh : 0<h := div_pos hS (by positivity)
  have hstep : h≤S/4 := by
    apply (div_le_iff₀ (by positivity : 0<8*k)).mpr
    nlinarith [mul_nonneg hS.le (show 0≤2*k-1 by linarith)]
  have hhR : h≤R/4 := hstep.trans (div_le_div_of_nonneg_right hSR (by norm_num))
  have hD : ∀ p∈filledDoublingPhysicalEndCylinderMap d k base '' Z, (filledShiftedFold (filledDoublingA d) ℓ p).1.val≤b := by
    rintro p ⟨z,hz,rfl⟩
    exact hZ z hz
  have hb := hstrip _ hD h hh hhR
  have ht := filledPhysicalScaledPatchC2Norm_le d hk (by positivity : 0≤S/8) base Z E
  rw [show (S/8)/k=h by dsimp only [h]; ring] at ht
  have hs := filledPhysicalScaledPatchC2Norm_eight_le d hk (by positivity : 0≤S/8) base hα1 Z E
  rw [show 8*(S/8)=S by ring] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (ht.trans hb) (by norm_num : (0 : ℝ)≤512))

theorem filledReceivingFoldedUnitPatch_radial_cap {d k ℓ : ℝ} (hk : 0<k) (hklo : 1/2≤k)
    (θ1 : ℝ) (Z : Set (filledDoublingComplexEndDomain d k (filledDoublingA d+ℓ,θ1)))
    (hZ : ∀ z∈Z, ‖z.val‖≤1) :
    ∀ z∈Z, (filledShiftedFold (filledDoublingA d) ℓ
      (filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+ℓ,θ1) z)).1.val≤filledDoublingA d+2 := by
  intro z hz
  change filledDoublingA d+|filledDoublingA d+ℓ+z.val.re/k-ℓ-filledDoublingA d|≤filledDoublingA d+2
  rw [show filledDoublingA d+ℓ+z.val.re/k-ℓ-filledDoublingA d=z.val.re/k by ring,abs_div,abs_of_pos hk]
  have hzr := (Complex.abs_re_le_norm z.val).trans (hZ z hz)
  apply add_le_add (le_refl _)
  apply (div_le_iff₀ hk).mpr
  linarith

end Steklov.Realization.Analytic
