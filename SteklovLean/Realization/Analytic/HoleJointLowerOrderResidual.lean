module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherFirstFieldDerivatives
public import SteklovLean.Realization.Analytic.HoleJointCutoffResidual

@[expose] public section

/-! Genuine joint radial/angular drift and potential residual Sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_ffb57606_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeJointLowerOrderSource {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) : Source HoleDyadicCylinder α :=
  sourceProduct br (-holeDyadicPoissonGradientSource hα1 R s
    (poissonNormalHolderCLM hα hα1 f).val.1 (holePoissonNormal_mean_zero hα hα1 f))+
  sourceProduct bθ (holeDyadicPoissonGradientSource hα1 R s
    (circleC2FirstHolderSource hα1.le f) (holePoissonFirst_mean_zero hα1.le f))+
  sourceProduct V (holeDyadicPoissonSource hα1 R s
    (circleC2ValueHolderSource hα1.le f) (holePoissonValue_mean_zero hα1.le f hf))

theorem norm_holeJointLowerOrderSource_le {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    ‖holeJointLowerOrderSource hR hs hα hα1 f hf br bθ V‖≤
      2*‖br‖*((16*R/s^2)*(weightedPoissonJointConstant α*‖(poissonNormalHolderCLM hα hα1 f).val.1‖))+
      2*‖bθ‖*((16*R/s^2)*(weightedPoissonJointConstant α*‖circleC2FirstHolderSource hα1.le f‖))+
      2*‖V‖*(4*(R/s)*(weightedPoissonJointConstant α*‖circleC2ValueHolderSource hα1.le f‖)) := by
  let N := holeDyadicPoissonGradientSource hα1 R s
    (poissonNormalHolderCLM hα hα1 f).val.1 (holePoissonNormal_mean_zero hα hα1 f)
  let A := holeDyadicPoissonGradientSource hα1 R s
    (circleC2FirstHolderSource hα1.le f) (holePoissonFirst_mean_zero hα1.le f)
  let Z := holeDyadicPoissonSource hα1 R s
    (circleC2ValueHolderSource hα1.le f) (holePoissonValue_mean_zero hα1.le f hf)
  have hn := norm_holeDyadicPoissonGradientSource_le hR hs hα1
    (poissonNormalHolderCLM hα hα1 f).val.1 (holePoissonNormal_mean_zero hα hα1 f)
  have ha := norm_holeDyadicPoissonGradientSource_le hR hs hα1
    (circleC2FirstHolderSource hα1.le f) (holePoissonFirst_mean_zero hα1.le f)
  have hz := norm_holeDyadicPoissonSource_le hR hs hα1
    (circleC2ValueHolderSource hα1.le f) (holePoissonValue_mean_zero hα1.le f hf)
  change ‖sourceProduct br (-N)+sourceProduct bθ A+sourceProduct V Z‖≤_
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  apply add_le_add
  · apply add_le_add
    · apply (norm_sourceProduct_le _ _).trans
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    · exact (norm_sourceProduct_le _ _).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  · exact (norm_sourceProduct_le _ _).trans (mul_le_mul_of_nonneg_left hz (by positivity))

theorem norm_holeJointLowerOrderSource_normalized_le {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    ‖(s^2) • holeJointLowerOrderSource hR hs hα hα1 f hf br bθ V‖≤
      32*‖br‖*R*weightedPoissonJointConstant α*‖(poissonNormalHolderCLM hα hα1 f).val.1‖+
      32*‖bθ‖*R*weightedPoissonJointConstant α*‖circleC2FirstHolderSource hα1.le f‖+
      8*‖V‖*R*s*weightedPoissonJointConstant α*‖circleC2ValueHolderSource hα1.le f‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
  apply (mul_le_mul_of_nonneg_left
    (norm_holeJointLowerOrderSource_le hR hs hα hα1 f hf br bθ V) (sq_nonneg s)).trans_eq
  field_simp [(hR.trans_le hs).ne']
  <;> ring

end Steklov.Realization.Analytic
