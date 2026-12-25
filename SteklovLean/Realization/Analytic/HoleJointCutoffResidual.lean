module

public import SteklovLean.Realization.Analytic.HoleDyadicCutoff
public import SteklovLean.Realization.Analytic.HoleDyadicPoissonGradient
public import SteklovLean.Realization.Analytic.HoleFixedCutoffResidual
public import SteklovLean.Realization.Analytic.HolePhysicalPoissonFirstDerivatives

@[expose] public section

/-! Actual joint cutoff commutator, with complete radial and angular regularity. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_8a8bdd18_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePoissonValue_mean_zero {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    (∫ θ, values (circleC2ValueHolderSource hα1 f) θ ∂AddCircle.haarAddCircle)=0 := by
  simpa only [circleC2ValueHolderSource_values] using hf

def holeJointCutoffResidualSource {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) : Source HoleDyadicCylinder α :=
  sourceProduct (holeDyadicCutoffSource (hR.trans_le hs).le hα1.le 2)
    (holeDyadicPoissonSource hα1 R s (circleC2ValueHolderSource hα1.le f) (holePoissonValue_mean_zero hα1.le f hf))+
  sourceProduct (holeDyadicCutoffSource (hR.trans_le hs).le hα1.le 1)
    (holeDyadicPoissonGradientSource hα1 R s (circleC2ValueHolderSource hα1.le f) (holePoissonValue_mean_zero hα1.le f hf))-
  (2 : ℝ) • sourceProduct (holeDyadicCutoffSource (hR.trans_le hs).le hα1.le 1)
    (holeDyadicPoissonGradientSource hα1 R s (poissonNormalHolderCLM hα hα1 f).val.1
      (holePoissonNormal_mean_zero hα hα1 f))

theorem holeJointCutoffResidualSource_zero_inside {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (hs1 : 2*s<1) :
    holeJointCutoffResidualSource hR hs hα hα1 f hf=0 := by
  unfold holeJointCutoffResidualSource
  rw [holeDyadicCutoffSource_zero_inside (hR.trans_le hs).le hs1 hα1.le 2 (by norm_num),
    holeDyadicCutoffSource_zero_inside (hR.trans_le hs).le hs1 hα1.le 1 (by norm_num)]
  apply source_ext
  intro p
  change values (0 : Source HoleDyadicCylinder α) p*_+values (0 : Source HoleDyadicCylinder α) p*_-
    2*(values (0 : Source HoleDyadicCylinder α) p*_)=values (0 : Source HoleDyadicCylinder α) p
  simp [values]

theorem holeJointCutoffResidualSource_zero_outside {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (hs2 : 2<s) :
    holeJointCutoffResidualSource hR hs hα hα1 f hf=0 := by
  unfold holeJointCutoffResidualSource
  rw [holeDyadicCutoffSource_zero_outside (hR.trans_le hs).le hs2 hα1.le 2,
    holeDyadicCutoffSource_zero_outside (hR.trans_le hs).le hs2 hα1.le 1]
  apply source_ext
  intro p
  change values (0 : Source HoleDyadicCylinder α) p*_+values (0 : Source HoleDyadicCylinder α) p*_-
    2*(values (0 : Source HoleDyadicCylinder α) p*_)=values (0 : Source HoleDyadicCylinder α) p
  simp [values]

theorem holeJointCutoffResidualSource_values {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (p : HoleDyadicCylinder) :
    values (holeJointCutoffResidualSource hR hs hα hα1 f hf) p=
      values (holeFixedCutoffResidualSource hR
        (hs.trans (le_mul_of_one_le_right (hR.trans_le hs).le p.1.property.1)) hα hα1 f) p.2 := by
  change values (holeDyadicCutoffSource _ _ 2) p*values (holeDyadicPoissonSource _ _ _ _ _) p+
    values (holeDyadicCutoffSource _ _ 1) p*values (holeDyadicPoissonGradientSource _ _ _ _ _) p-
    2*(values (holeDyadicCutoffSource _ _ 1) p*values (holeDyadicPoissonGradientSource _ _ _ _ _) p)=_
  rw [holeDyadicCutoffSource_values,holeDyadicCutoffSource_values,
    holeDyadicPoissonSource_values hR hs,holeExteriorPoissonContinuous_source_values,
    holeDyadicPoissonGradientSource_values hR hs,holeDyadicPoissonGradientSource_values hR hs]
  change filledRadialCutoffDerivative 2 (s*p.1.val)*values (holeExteriorPoissonSource hR _ _) p.2+
    filledRadialCutoffDerivative 1 (s*p.1.val)*((1/(s*p.1.val))*values (holeExteriorPoissonSource hR _ _) p.2)-
    2*(filledRadialCutoffDerivative 1 (s*p.1.val)*((1/(s*p.1.val))*values (holeExteriorPoissonSource hR _ _) p.2))=
    (filledRadialCutoffDerivative 2 (s*p.1.val)+filledRadialCutoffDerivative 1 (s*p.1.val)/(s*p.1.val))*
      values (holeExteriorPoissonSource hR _ _) p.2+
    (2*filledRadialCutoffDerivative 1 (s*p.1.val))*((-1/(s*p.1.val))*values (holeExteriorPoissonSource hR _ _) p.2)
  ring

end Steklov.Realization.Analytic
