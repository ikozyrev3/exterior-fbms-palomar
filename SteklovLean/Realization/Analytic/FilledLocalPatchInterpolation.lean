module

public import SteklovLean.Realization.Analytic.FilledFirstDerivativeLocalInterpolation
public import SteklovLean.Realization.Analytic.FilledMixedDerivativeLocalInterpolation
public import SteklovLean.Realization.Analytic.FilledScaledPatchC2Norm

@[expose] public section

/-! A full actual patch norm from local rectangle values and the complete
jet Holder norm, with forward intervals at the closed radial boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledScaledPatchC2Norm_local_interpolation {a A B h : ℝ} {α : ℝ≥0}
    (E : FilledC2HolderJet a α) (D : Set (FilledCylinder a)) (hh : 0<h)
    (hA : 0≤A) (hB : 0≤B)
    (hrect : ∀ p∈D, ∃ θ : ℝ, (θ : AddCircle (2*Real.pi))=p.2 ∧
      ∀ s : Ici a, p.1.val≤s.val → s.val≤p.1.val+2*h →
        ∀ y∈Icc θ (θ+2*h), |values (E.val 0) (s,(y : AddCircle (2*Real.pi)))|≤A)
    (hjet : ‖E‖*h^2*(2*h)^(α : ℝ)≤B) :
    filledScaledPatchC2Norm h D E≤25*A+65*B := by
  apply filledScaledPatchC2Norm_le E D hh.le hA hB
  · intro p hp
    obtain ⟨θ,hθ,hv⟩ := hrect p hp
    have he := hv p.1 le_rfl (by linarith) θ ⟨le_rfl,by linarith⟩
    rw [hθ] at he
    exact he
  · intro i p hp
    obtain ⟨θ,hθ,hv⟩ := hrect p hp
    have he := filledC2_first_block_local_interpolation E hh p.1 θ hv i
    rw [hθ] at he
    have hb := mul_le_mul_of_nonneg_left hjet (by norm_num : (0 : ℝ)≤13)
    apply he.trans
    nlinarith only [hb]
  · intro i p hp
    obtain ⟨θ,hθ,hv⟩ := hrect p hp
    have he := filledC2_second_block_local_interpolation E hh p.1 θ hv i
    rw [hθ] at he
    have hb := mul_le_mul_of_nonneg_left hjet (by norm_num : (0 : ℝ)≤12)
    apply he.trans
    nlinarith only [hb]
  · intro i
    have hi : ‖quotient (E.val i)‖≤‖E‖ :=
      (le_max_right ‖values (E.val i)‖ ‖quotient (E.val i)‖).trans
        (norm_filledC2HolderJet_coordinate_le E i)
    calc
      _ ≤ h^2*h^(α : ℝ)*‖E‖ := mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ h^2*(2*h)^(α : ℝ)*‖E‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hh.le (by linarith) α.property) (sq_nonneg h)) (norm_nonneg E)
      _ = ‖E‖*h^2*(2*h)^(α : ℝ) := by ring
      _ ≤ B := hjet

end Steklov.Realization.Analytic
