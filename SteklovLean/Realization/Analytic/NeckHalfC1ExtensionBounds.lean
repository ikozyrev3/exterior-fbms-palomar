module

public import SteklovLean.CircleFourierL2
public import SteklovLean.Realization.Analytic.NeckHalfC1EvenExtension

@[expose] public section

/-! Universal bounds for the actual even C1 extension. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def halfNeumannC1ExtensionConstant : ℝ := 2+16*Real.pi

theorem norm_halfNeumannC1DerivativeSource_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) :
    ‖halfNeumannC1DerivativeSource hα0 F‖ ≤ 2*‖F‖ :=
  (norm_halfCircleOddSource_le hα0 F.val.val.2 ((mem_halfNeumannC1Submodule_iff α F.val).mp F.property)).trans (mul_le_mul_of_nonneg_left (norm_snd_le F.val.val) (by norm_num))

theorem norm_halfNeumannC1DerivativeMap_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) :
    ‖halfNeumannC1DerivativeMap hα0 F‖ ≤ 2*‖F‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  exact (abs_values_le_norm (halfNeumannC1DerivativeSource hα0 F) θ).trans (norm_halfNeumannC1DerivativeSource_le hα0 F)

theorem norm_halfNeumannC1ValueMap_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (F : HalfNeumannC1Jet α) :
    ‖halfNeumannC1ValueMap hα0 F‖ ≤ (1+8*Real.pi)*‖F‖ := by
  have hv : ‖F.val.val.1 (halfAngleEndpoint false)‖ ≤ ‖F‖ :=
    (F.val.val.1.norm_coe_le_norm _).trans (norm_fst_le F.val.val)
  have hc : ‖ContinuousMap.const (AddCircle (2*Real.pi)) (F.val.val.1 (halfAngleEndpoint false))‖ ≤ ‖F‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => hv)
  have hg := mul_le_mul_of_nonneg_left (norm_halfNeumannC1DerivativeMap_le hα0 F) (by positivity : 0 ≤ 4*Real.pi)
  calc
    _ ≤ ‖anchoredCirclePrimitive (halfNeumannC1DerivativeMap hα0 F) (integral_halfNeumannC1DerivativeMap_eq_zero hα0 F) (-(Real.pi/2))‖+
        ‖ContinuousMap.const (AddCircle (2*Real.pi)) (F.val.val.1 (halfAngleEndpoint false))‖ := norm_add_le _ _
    _ ≤ (4*Real.pi)*‖halfNeumannC1DerivativeMap hα0 F‖+‖F‖ := add_le_add (norm_anchoredCirclePrimitive_le _ _ _) hc
    _ ≤ _ := by nlinarith only [hg]

theorem norm_halfNeumannC1ValueSource_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) :
    ‖halfNeumannC1ValueSource hα0 hα1 F‖ ≤ halfNeumannC1ExtensionConstant*‖F‖ := by
  have hb : ‖halfNeumannC1ValueSource hα0 hα1 F‖ ≤
      max (2*‖halfNeumannC1ValueMap hα0 F‖) ‖halfNeumannC1DerivativeMap hα0 F‖ :=
    norm_boundedLipschitzHolderSource_le hα1 _ _ _ (norm_nonneg _) _ (norm_nonneg _) _
  apply hb.trans
  apply max_le
  · unfold halfNeumannC1ExtensionConstant
    nlinarith only [norm_halfNeumannC1ValueMap_le hα0 F]
  · exact (norm_halfNeumannC1DerivativeMap_le hα0 F).trans
      (mul_le_mul_of_nonneg_right (by unfold halfNeumannC1ExtensionConstant; linarith [Real.pi_pos]) (norm_nonneg F))

theorem norm_halfNeumannC1CircleExtension_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfNeumannC1Jet α) :
    ‖halfNeumannC1CircleExtension hα0 hα1 F‖ ≤ halfNeumannC1ExtensionConstant*‖F‖ := by
  change max ‖halfNeumannC1ValueSource hα0 hα1 F‖ ‖halfNeumannC1DerivativeSource hα0 F‖ ≤ _
  exact max_le (norm_halfNeumannC1ValueSource_le hα0 hα1 F)
    ((norm_halfNeumannC1DerivativeSource_le hα0 F).trans
      (mul_le_mul_of_nonneg_right (by unfold halfNeumannC1ExtensionConstant; linarith [Real.pi_pos]) (norm_nonneg F)))


end Steklov.Realization.Analytic.Neck
