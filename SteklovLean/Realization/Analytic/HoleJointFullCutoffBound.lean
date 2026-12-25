module

public import SteklovLean.Realization.Analytic.HoleJointCutoffResidualBound
public import SteklovLean.Realization.Analytic.HoleJointFullCutoffResidual

@[expose] public section

/-! Scale-normalized joint full residual estimates, retaining every coefficient norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_74466db8_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeJointCutoffResidual_scaled_bound {R s : ℝ} (hR : 0<R) (hs : R≤s) (hs2 : s≤2)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    s^2*‖holeJointCutoffResidualSource hR hs hα hα1 f hf‖≤
      4*(holeJointCutoffResidualConstant α*R*(‖circleC2ValueHolderSource hα1.le f‖+
        ‖(poissonNormalHolderCLM hα hα1 f).val.1‖)) := by
  have hsq : s^2≤4 := by nlinarith [hR.trans_le hs]
  exact mul_le_mul hsq (norm_holeJointCutoffResidualSource_le hR hs hα hα1 f hf)
    (norm_nonneg _) (by norm_num)

theorem holeJointValue_scaled_bound {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hm : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) :
    s^2*‖holeDyadicPoissonSource hα1 R s q hm‖≤
      4*R*s*weightedPoissonJointConstant α*‖q‖ := by
  apply (mul_le_mul_of_nonneg_left (norm_holeDyadicPoissonSource_le hR hs hα1 q hm) (sq_nonneg s)).trans_eq
  field_simp [(hR.trans_le hs).ne']
  <;> ring

def holeJointFullCutoffBoundValue (α : ℝ≥0) (R s v n a b c d : ℝ) : ℝ :=
  R*(4*holeJointCutoffResidualConstant α*(v+
        n)+
        64*holeDyadicCutoffConstant 0*weightedPoissonJointConstant α*
          (b*n+c*a))+
      R*s*(16*weightedPoissonJointConstant α*v*
        (holeDyadicCutoffConstant 0*d+holeDyadicCutoffConstant 1*b))

theorem holeFullCutoff_bound_arithmetic {E P L Z k c0 c1 R s w v n a b c d : ℝ}
    (hc0 : 0≤c0) (hc1 : 0≤c1) (hb : 0≤b)
    (ht : s^2*E≤s^2*(P+2*c0*L+4*c1*b*Z))
    (hp : s^2*P≤4*(k*R*(v+n)))
    (hl : s^2*L≤32*b*R*w*n+32*c*R*w*a+8*d*R*s*w*v)
    (hz : s^2*Z≤4*R*s*w*v) :
    s^2*E≤R*(4*k*(v+n)+64*c0*w*(b*n+c*a))+R*s*(16*w*v*(c0*d+c1*b)) := by
  have hL := mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num : (0 : ℝ)≤2) hc0)
  have hZ := mul_le_mul_of_nonneg_left hz
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤4) hc1) hb)
  nlinarith only [ht,hp,hL,hZ]

theorem norm_holeJointFullCutoffResidualSource_normalized_le_of_le_two {R s : ℝ} (hR : 0<R) (hs : R≤s) (hs2 : s≤2)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    ‖(s^2) • holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V‖≤
      holeJointFullCutoffBoundValue α R s ‖circleC2ValueHolderSource hα1.le f‖
        ‖(poissonNormalHolderCLM hα hα1 f).val.1‖ ‖circleC2FirstHolderSource hα1.le f‖ ‖br‖ ‖bθ‖ ‖V‖ := by
  have hp := holeJointCutoffResidual_scaled_bound hR hs hs2 hα hα1 f hf
  have hl := norm_holeJointLowerOrderSource_normalized_le hR hs hα hα1 f hf br bθ V
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)] at hl ⊢
  have hz := holeJointValue_scaled_bound hR hs hα1 (circleC2ValueHolderSource hα1.le f)
    (holePoissonValue_mean_zero hα1.le f hf)
  have ht := mul_le_mul_of_nonneg_left (norm_holeJointFullCutoffResidualSource_le hR hs hs2 hα hα1 f hf br bθ V) (sq_nonneg s)
  exact holeFullCutoff_bound_arithmetic (holeDyadicCutoffConstant_nonneg 0)
    (holeDyadicCutoffConstant_nonneg 1) (norm_nonneg br) ht hp hl hz

theorem norm_holeJointFullCutoffResidualSource_normalized_le {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    ‖(s^2) • holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V‖≤
      holeJointFullCutoffBoundValue α R s ‖circleC2ValueHolderSource hα1.le f‖
        ‖(poissonNormalHolderCLM hα hα1 f).val.1‖ ‖circleC2FirstHolderSource hα1.le f‖ ‖br‖ ‖bθ‖ ‖V‖ := by
  by_cases hs2 : s≤2
  · exact norm_holeJointFullCutoffResidualSource_normalized_le_of_le_two hR hs hs2 hα hα1 f hf br bθ V
  rw [holeJointFullCutoffResidualSource_zero_outside hR hs hα hα1 f hf br bθ V (lt_of_not_ge hs2),smul_zero,norm_zero]
  unfold holeJointFullCutoffBoundValue
  have hK := holeJointCutoffResidualConstant_nonneg α
  have hW := weightedPoissonJointConstant_nonneg α
  have hC0 := holeDyadicCutoffConstant_nonneg 0
  have hC1 := holeDyadicCutoffConstant_nonneg 1
  have hs0 := hR.trans_le hs
  positivity

end Steklov.Realization.Analytic
