module

public import SteklovLean.Realization.Analytic.HoleJointFullCutoffBound
public import SteklovLean.Realization.Analytic.HolePhysicalPoissonSource

@[expose] public section

/-! Full Euclidean annulus residual normalized by the dyadic patch scale squared. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_8b49c39c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holePhysicalNormalizedFullCutoffResidualSource {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) : Source (HolePhysicalAnnulus s) α :=
  holePhysicalSource (hR.trans_le hs)
    ((s^2) • holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V)

theorem holePhysicalNormalizedFullCutoffResidualSource_scaled_norm_le {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    sourceScaledHolderNorm s (holePhysicalNormalizedFullCutoffResidualSource hR hs hα hα1 f hf br bθ V)≤
      (1+Real.pi^(α : ℝ))*(holeJointFullCutoffBoundValue α R s
        ‖circleC2ValueHolderSource hα1.le f‖ ‖(poissonNormalHolderCLM hα hα1 f).val.1‖
        ‖circleC2FirstHolderSource hα1.le f‖ ‖br‖ ‖bθ‖ ‖V‖) := by
  exact (holePhysicalSource_scaled_norm_le _ _).trans
    (mul_le_mul_of_nonneg_left
      (norm_holeJointFullCutoffResidualSource_normalized_le hR hs hα hα1 f hf br bθ V) (by positivity))

theorem holePhysicalNormalizedFullCutoffResidualSource_values {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) (p : HoleDyadicCylinder) :
    values (holePhysicalNormalizedFullCutoffResidualSource hR hs hα hα1 f hf br bθ V)
      (holePhysicalAnnulusHomeomorph (hR.trans_le hs) p)=
      s^2*values (holeFullCutoffResidualSource hR
        (hs.trans (le_mul_of_one_le_right (hR.trans_le hs).le p.1.property.1)) hα hα1 f
        (holeDyadicSourceSlice br p.1) (holeDyadicSourceSlice bθ p.1) (holeDyadicSourceSlice V p.1)) p.2 := by
  rw [holePhysicalNormalizedFullCutoffResidualSource,holePhysicalSource_values]
  change s^2*values (holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V) p=_
  rw [holeJointFullCutoffResidualSource_values]

theorem holePhysicalNormalizedFullCutoffResidualSource_operator {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) (x : Icc (1 : ℝ) 2) (θ : ℝ) (hp : R<s*x.val) :
    values (holePhysicalNormalizedFullCutoffResidualSource hR hs hα hα1 f hf br bθ V)
      (holePhysicalAnnulusHomeomorph (hR.trans_le hs) (x,(θ : AddCircle (2*Real.pi))))=
      s^2*holePolarOperatorValue (holeDyadicSourceSlice br x) (holeDyadicSourceSlice bθ x)
        (holeDyadicSourceSlice V x) (holeFixedCutoffValue R f.val.1) (s*x.val) θ := by
  rw [holePhysicalNormalizedFullCutoffResidualSource_values,holeFullCutoffResidualSource_values hR hp]

end Steklov.Realization.Analytic
