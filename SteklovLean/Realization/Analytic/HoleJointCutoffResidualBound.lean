module

public import SteklovLean.Realization.Analytic.HoleJointCutoffResidual

@[expose] public section

/-! Uniform joint Euclidean O(R) bound for the actual fixed-cutoff polar residual. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_64a56675_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeJointCutoffResidualConstant (α : ℝ≥0) : ℝ :=
  (16*holeDyadicCutoffConstant 2+384*holeDyadicCutoffConstant 1)*weightedPoissonJointConstant α

theorem holeJointCutoffResidualConstant_nonneg (α : ℝ≥0) :
    0≤holeJointCutoffResidualConstant α := by
  unfold holeJointCutoffResidualConstant
  exact mul_nonneg (by linarith [holeDyadicCutoffConstant_nonneg 2,holeDyadicCutoffConstant_nonneg 1])
    (weightedPoissonJointConstant_nonneg α)

theorem norm_holeTransitionPoisson_le {R s : ℝ} (hR : 0<R) (hs : R≤s) (hs1 : 1/2≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hm : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeDyadicPoissonSource hα1 R s q hm‖≤8*R*weightedPoissonJointConstant α*‖q‖ := by
  have hs0 := hR.trans_le hs
  have hr : R/s≤2*R := (div_le_iff₀ hs0).mpr (by nlinarith)
  have h := norm_holeDyadicPoissonSource_le hR hs hα1 q hm
  have he := mul_le_mul_of_nonneg_right hr
    (mul_nonneg (weightedPoissonJointConstant_nonneg α) (norm_nonneg q))
  nlinarith only [h,he]

theorem norm_holeTransitionPoissonGradient_le {R s : ℝ} (hR : 0<R) (hs : R≤s) (hs1 : 1/2≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hm : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeDyadicPoissonGradientSource hα1 R s q hm‖≤64*R*weightedPoissonJointConstant α*‖q‖ := by
  have hs0 := hR.trans_le hs
  have hr : R/s^2≤4*R := (div_le_iff₀ (sq_pos_of_pos hs0)).mpr (by nlinarith [sq_nonneg (s-1/2)])
  have h := norm_holeDyadicPoissonGradientSource_le hR hs hα1 q hm
  have he := mul_le_mul_of_nonneg_right hr
    (mul_nonneg (weightedPoissonJointConstant_nonneg α) (norm_nonneg q))
  simp only [div_eq_mul_inv] at h he
  nlinarith only [h,he]

theorem norm_holeJointCutoffResidualSource_le {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeJointCutoffResidualSource hR hs hα hα1 f hf‖≤
      holeJointCutoffResidualConstant α*R*(‖circleC2ValueHolderSource hα1.le f‖+
        ‖(poissonNormalHolderCLM hα hα1 f).val.1‖) := by
  have hnonneg : 0≤holeJointCutoffResidualConstant α*R*(‖circleC2ValueHolderSource hα1.le f‖+
      ‖(poissonNormalHolderCLM hα hα1 f).val.1‖) :=
    mul_nonneg (mul_nonneg (holeJointCutoffResidualConstant_nonneg α) hR.le) (by positivity)
  by_cases hi : 2*s<1
  · rw [holeJointCutoffResidualSource_zero_inside hR hs hα hα1 f hf hi,norm_zero]
    exact hnonneg
  by_cases ho : 2<s
  · rw [holeJointCutoffResidualSource_zero_outside hR hs hα hα1 f hf ho,norm_zero]
    exact hnonneg
  have hs0 := hR.trans_le hs
  have hs2 : s≤2 := le_of_not_gt ho
  have hs1 : 1/2≤s := by linarith
  let V := circleC2ValueHolderSource hα1.le f
  let N := (poissonNormalHolderCLM hα hα1 f).val.1
  let W := weightedPoissonJointConstant α
  let A := holeDyadicPoissonSource hα1 R s V (holePoissonValue_mean_zero hα1.le f hf)
  let G := holeDyadicPoissonGradientSource hα1 R s V (holePoissonValue_mean_zero hα1.le f hf)
  let H := holeDyadicPoissonGradientSource hα1 R s N (holePoissonNormal_mean_zero hα hα1 f)
  let C1 := holeDyadicCutoffSource hs0.le hα1.le 1
  let C2 := holeDyadicCutoffSource hs0.le hα1.le 2
  have hW : 0≤W := weightedPoissonJointConstant_nonneg α
  have hA : ‖A‖≤8*R*W*‖V‖ := norm_holeTransitionPoisson_le hR hs hs1 hα1 V
    (holePoissonValue_mean_zero hα1.le f hf)
  have hG : ‖G‖≤64*R*W*‖V‖ := norm_holeTransitionPoissonGradient_le hR hs hs1 hα1 V
    (holePoissonValue_mean_zero hα1.le f hf)
  have hH : ‖H‖≤64*R*W*‖N‖ := norm_holeTransitionPoissonGradient_le hR hs hs1 hα1 N
    (holePoissonNormal_mean_zero hα hα1 f)
  have hC1 : ‖C1‖≤holeDyadicCutoffConstant 1 := norm_holeDyadicCutoffSource_le hs0.le hs2 hα1.le 1
  have hC2 : ‖C2‖≤holeDyadicCutoffConstant 2 := norm_holeDyadicCutoffSource_le hs0.le hs2 hα1.le 2
  have hp1 : ‖sourceProduct C2 A‖≤2*holeDyadicCutoffConstant 2*(8*R*W*‖V‖) :=
    (norm_sourceProduct_le _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hC2 (by norm_num : (0 : ℝ)≤2)) hA
      (norm_nonneg _) (by linarith [holeDyadicCutoffConstant_nonneg 2]))
  have hp2 : ‖sourceProduct C1 G‖≤2*holeDyadicCutoffConstant 1*(64*R*W*‖V‖) :=
    (norm_sourceProduct_le _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hC1 (by norm_num : (0 : ℝ)≤2)) hG
      (norm_nonneg _) (by linarith [holeDyadicCutoffConstant_nonneg 1]))
  have hp3 : ‖sourceProduct C1 H‖≤2*holeDyadicCutoffConstant 1*(64*R*W*‖N‖) :=
    (norm_sourceProduct_le _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hC1 (by norm_num : (0 : ℝ)≤2)) hH
      (norm_nonneg _) (by linarith [holeDyadicCutoffConstant_nonneg 1]))
  change ‖sourceProduct C2 A+sourceProduct C1 G-(2 : ℝ) • sourceProduct C1 H‖≤_
  have ht := (norm_sub_le (sourceProduct C2 A+sourceProduct C1 G) ((2 : ℝ) • sourceProduct C1 H)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<2)] at ht
  change _≤(16*holeDyadicCutoffConstant 2+384*holeDyadicCutoffConstant 1)*W*R*(‖V‖+‖N‖)
  have he1 := mul_nonneg (holeDyadicCutoffConstant_nonneg 1) (mul_nonneg (mul_nonneg hR.le hW) (norm_nonneg V))
  have he2 := mul_nonneg (holeDyadicCutoffConstant_nonneg 2) (mul_nonneg (mul_nonneg hR.le hW) (norm_nonneg N))
  have he3 := mul_nonneg (holeDyadicCutoffConstant_nonneg 1) (mul_nonneg (mul_nonneg hR.le hW) (norm_nonneg N))
  nlinarith only [ht,hp1,hp2,hp3,he1,he2,he3]


end Steklov.Realization.Analytic
