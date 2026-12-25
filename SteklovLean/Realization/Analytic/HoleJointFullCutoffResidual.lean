module

public import SteklovLean.Realization.Analytic.HoleFullCutoffResidual
public import SteklovLean.Realization.Analytic.HoleJointResidualSlices

@[expose] public section

/-! Full fixed-cutoff residual with genuine joint coefficient Sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_370e010d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeJointFullCutoffResidualSource {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) : Source HoleDyadicCylinder α :=
  holeJointCutoffResidualSource hR hs hα hα1 f hf+
  sourceProduct (holeDyadicCutoffSource (hR.trans_le hs).le hα1.le 0)
    (holeJointLowerOrderSource hR hs hα hα1 f hf br bθ V)+
  sourceProduct (holeDyadicCutoffSource (hR.trans_le hs).le hα1.le 1)
    (sourceProduct br (holeDyadicPoissonSource hα1 R s
      (circleC2ValueHolderSource hα1.le f) (holePoissonValue_mean_zero hα1.le f hf)))

theorem holeJointFullCutoffResidualSource_values {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) (p : HoleDyadicCylinder) :
    values (holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V) p=
      values (holeFullCutoffResidualSource hR
        (hs.trans (le_mul_of_one_le_right (hR.trans_le hs).le p.1.property.1)) hα hα1 f
        (holeDyadicSourceSlice br p.1) (holeDyadicSourceSlice bθ p.1) (holeDyadicSourceSlice V p.1)) p.2 := by
  change values (holeJointCutoffResidualSource _ _ _ _ _ _) p+
    values (holeDyadicCutoffSource _ _ 0) p*values (holeJointLowerOrderSource _ _ _ _ _ _ _ _ _) p+
    values (holeDyadicCutoffSource _ _ 1) p*(values br p*values (holeDyadicPoissonSource _ _ _ _ _) p)=_
  rw [holeJointCutoffResidualSource_values,holeDyadicCutoffSource_values,holeDyadicCutoffSource_values,
    holeJointLowerOrderSource_values,holeDyadicPoissonSource_values hR hs,holeExteriorPoissonContinuous_source_values]
  rfl

theorem holeJointFullCutoffResidualSource_zero_outside {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) (hs2 : 2<s) :
    holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V=0 := by
  unfold holeJointFullCutoffResidualSource
  rw [holeJointCutoffResidualSource_zero_outside hR hs hα hα1 f hf hs2,
    holeDyadicCutoffSource_zero_outside (hR.trans_le hs).le hs2 hα1.le 0,
    holeDyadicCutoffSource_zero_outside (hR.trans_le hs).le hs2 hα1.le 1]
  apply source_ext
  intro p
  change values (0 : Source HoleDyadicCylinder α) p+
    values (0 : Source HoleDyadicCylinder α) p*_+values (0 : Source HoleDyadicCylinder α) p*_=values (0 : Source HoleDyadicCylinder α) p
  simp [values]

theorem norm_holeJointFullCutoffResidualSource_le {R s : ℝ} (hR : 0<R) (hs : R≤s) (hs2 : s≤2)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (br bθ V : Source HoleDyadicCylinder α) :
    ‖holeJointFullCutoffResidualSource hR hs hα hα1 f hf br bθ V‖≤
      ‖holeJointCutoffResidualSource hR hs hα hα1 f hf‖+
      2*holeDyadicCutoffConstant 0*‖holeJointLowerOrderSource hR hs hα hα1 f hf br bθ V‖+
      4*holeDyadicCutoffConstant 1*‖br‖*‖holeDyadicPoissonSource hα1 R s
        (circleC2ValueHolderSource hα1.le f) (holePoissonValue_mean_zero hα1.le f hf)‖ := by
  let C0 := holeDyadicCutoffSource (hR.trans_le hs).le hα1.le 0
  let C1 := holeDyadicCutoffSource (hR.trans_le hs).le hα1.le 1
  let L := holeJointLowerOrderSource hR hs hα hα1 f hf br bθ V
  let Z := holeDyadicPoissonSource hα1 R s (circleC2ValueHolderSource hα1.le f)
    (holePoissonValue_mean_zero hα1.le f hf)
  have hc0 : ‖C0‖≤holeDyadicCutoffConstant 0 := norm_holeDyadicCutoffSource_le _ hs2 hα1.le 0
  have hc1 : ‖C1‖≤holeDyadicCutoffConstant 1 := norm_holeDyadicCutoffSource_le _ hs2 hα1.le 1
  have hL : ‖sourceProduct C0 L‖≤2*holeDyadicCutoffConstant 0*‖L‖ :=
    (norm_sourceProduct_le _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0 (by norm_num)) (norm_nonneg L))
  have hZ : ‖sourceProduct C1 (sourceProduct br Z)‖≤4*holeDyadicCutoffConstant 1*‖br‖*‖Z‖ := by
    apply (norm_sourceProduct_le _ _).trans
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ)≤2))
      (norm_sourceProduct_le br Z) (norm_nonneg _) (by linarith [holeDyadicCutoffConstant_nonneg 1])
    nlinarith only [h]
  change ‖holeJointCutoffResidualSource hR hs hα hα1 f hf+sourceProduct C0 L+
    sourceProduct C1 (sourceProduct br Z)‖≤_
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add le_rfl hL) hZ)

end Steklov.Realization.Analytic
