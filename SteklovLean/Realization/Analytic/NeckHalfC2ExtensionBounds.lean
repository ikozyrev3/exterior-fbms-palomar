module

public import SteklovLean.CircleFourierL2
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.NeckHalfC2EvenExtension

@[expose] public section

/-! A universal quantitative bound for the actual half Neumann C2 extension. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def halfNeumannC2ExtensionConstant : ℝ := 1+4*Real.pi+16*Real.pi^2

theorem norm_halfNeumannSecondCircleSource_le {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    ‖halfNeumannSecondCircleSource F‖ ≤ ‖F‖ :=
  (norm_halfCircleSourceExtension_apply_le α _).trans
    ((norm_snd_le F.val.val.2).trans (norm_snd_le F.val.val))

theorem norm_halfNeumannSecondCircleMap_le {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    ‖halfNeumannSecondCircleMap F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro θ
  exact (abs_values_le_norm (halfNeumannSecondCircleSource F) θ).trans (norm_halfNeumannSecondCircleSource_le F)

theorem norm_halfNeumannFirstCircleMap_le {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    ‖halfNeumannFirstCircleMap F‖ ≤ (4*Real.pi)*‖F‖ :=
  (norm_anchoredCirclePrimitive_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_halfNeumannSecondCircleMap_le F) (by positivity))

theorem norm_halfNeumannHeightCircleMap_le {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    ‖halfNeumannHeightCircleMap F‖ ≤ (1+16*Real.pi^2)*‖F‖ := by
  have hv : ‖F.val.val.1 (halfAngleEndpoint false)‖ ≤ ‖F‖ :=
    (F.val.val.1.norm_coe_le_norm _).trans (norm_fst_le F.val.val)
  have hc : ‖ContinuousMap.const (AddCircle (2*Real.pi)) (F.val.val.1 (halfAngleEndpoint false))‖ ≤ ‖F‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => hv)
  have hg := mul_le_mul_of_nonneg_left (norm_halfNeumannFirstCircleMap_le F) (by positivity : 0 ≤ 4*Real.pi)
  calc
    _ ≤ ‖anchoredCirclePrimitive (halfNeumannFirstCircleMap F) (integral_halfNeumannFirstCircleMap_eq_zero F) (-(Real.pi/2))‖+
        ‖ContinuousMap.const (AddCircle (2*Real.pi)) (F.val.val.1 (halfAngleEndpoint false))‖ := norm_add_le _ _
    _ ≤ (4*Real.pi)*‖halfNeumannFirstCircleMap F‖+‖F‖ := add_le_add (norm_anchoredCirclePrimitive_le _ _ _) hc
    _ ≤ _ := by nlinarith only [hg]

theorem norm_halfNeumannC2CircleExtension_le {α : ℝ≥0} (F : HalfNeumannC2Jet α) :
    ‖halfNeumannC2CircleExtension F‖ ≤ halfNeumannC2ExtensionConstant*‖F‖ := by
  change max ‖halfNeumannHeightCircleMap F‖
    (max ‖halfNeumannFirstCircleMap F‖ ‖halfNeumannSecondCircleSource F‖) ≤ _
  apply max_le
  · exact (norm_halfNeumannHeightCircleMap_le F).trans
      (mul_le_mul_of_nonneg_right (by unfold halfNeumannC2ExtensionConstant; linarith [Real.pi_pos]) (norm_nonneg F))
  · apply max_le
    · exact (norm_halfNeumannFirstCircleMap_le F).trans
        (mul_le_mul_of_nonneg_right (by unfold halfNeumannC2ExtensionConstant; nlinarith [sq_nonneg Real.pi]) (norm_nonneg F))
    · exact (norm_halfNeumannSecondCircleSource_le F).trans
        (by have h : (1 : ℝ) ≤ halfNeumannC2ExtensionConstant := by
              unfold halfNeumannC2ExtensionConstant; nlinarith [Real.pi_pos,sq_nonneg Real.pi]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg F))


end Steklov.Realization.Analytic.Neck
