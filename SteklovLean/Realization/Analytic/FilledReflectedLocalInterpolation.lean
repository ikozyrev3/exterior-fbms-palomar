module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.FilledFirstDerivativeLocalInterpolation
public import SteklovLean.Realization.Analytic.FilledMixedDerivativeLocalInterpolation
public import SteklovLean.Realization.Analytic.FilledReflectedPatchEstimate

@[expose] public section

/-! Reflected patch control from original local function values alone,
with an explicit complete-jet Holder remainder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledShiftedNeumannJet_local_interpolation {a A B h ℓ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (E : FilledC2HolderJet a α)
    (hN : ∀ θ, filledJetRobinValue 0 E θ=0) (D : Set (FilledCylinder a)) (hh : 0<h)
    (hA : 0≤A) (hB : 0≤B)
    (hrect : ∀ p∈D, ∃ θ : ℝ, (θ : AddCircle (2*Real.pi))=(filledShiftedFold a ℓ p).2 ∧
      ∀ s : Ici a, (filledShiftedFold a ℓ p).1.val≤s.val →
        s.val≤(filledShiftedFold a ℓ p).1.val+2*h →
        ∀ y∈Icc θ (θ+2*h), |values (E.val 0) (s,(y : AddCircle (2*Real.pi)))|≤A)
    (hjet : ‖E‖*h^2*(2*h)^(α : ℝ)≤B) :
    filledScaledPatchC2Norm h D (filledShiftedNeumannJet hα E hN ℓ)≤25*A+130*B := by
  have hholder : h^2*h^(α : ℝ)*‖E‖≤B := by
    calc
      _ ≤ h^2*(2*h)^(α : ℝ)*‖E‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hh.le (by linarith) α.property) (sq_nonneg h)) (norm_nonneg E)
      _ = ‖E‖*h^2*(2*h)^(α : ℝ) := by ring
      _ ≤ B := hjet
  have hb : filledScaledPatchC2Norm h D (filledShiftedNeumannJet hα E hN ℓ)≤25*A+65*(2*B) := by
    apply filledShiftedNeumannJet_scaled_patch_bound hα E hN D hh.le hA (by positivity : 0≤2*B)
    · intro p hp
      obtain ⟨θ,hθ,hv⟩ := hrect p hp
      have he := hv (filledShiftedFold a ℓ p).1 le_rfl (by linarith) θ ⟨le_rfl,by linarith⟩
      rw [hθ] at he
      exact he
    · intro i p hp
      obtain ⟨θ,hθ,hv⟩ := hrect p hp
      have he := filledC2_first_block_local_interpolation E hh (filledShiftedFold a ℓ p).1 θ hv i
      rw [hθ] at he
      nlinarith only [he,hjet,hB]
    · intro i p hp
      obtain ⟨θ,hθ,hv⟩ := hrect p hp
      have he := filledC2_second_block_local_interpolation E hh (filledShiftedFold a ℓ p).1 θ hv i
      rw [hθ] at he
      nlinarith only [he,hjet,hB]
    · nlinarith only [hholder]
  exact hb.trans_eq (by ring)

end Steklov.Realization.Analytic
