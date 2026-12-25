module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.CircleDerivativeHolderLift
public import SteklovLean.Realization.Analytic.NeckGlobalMixedCircleHolder
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedDerivative
public import SteklovLean.Realization.Analytic.WholeCylinderFlatReverseMixed

@[expose] public section

/-! Actual C1,alpha Robin data of the flat particular field on any circle.
Both value and angular derivative are constructed from genuine derivatives. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_a1f48e51_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def wholeCylinderFlatValueCircleSource {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (q : Source GlobalAngularCylinder α) (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t : ℝ) :
    Source (AddCircle (2*Real.pi)) α :=
  circleDerivativeHolderSource hα1 (wholeCylinderFlatCircle q false t)
    (wholeCylinderFlatAngularCircle hα q hq t) (hasDerivAt_angular_wholeCylinderFlatCircle hα q hq t)

def wholeCylinderFlatRadialCircleSource {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (q : Source GlobalAngularCylinder α) (t : ℝ) : Source (AddCircle (2*Real.pi)) α :=
  circleDerivativeHolderSource hα1 (wholeCylinderFlatCircle q true t)
    (globalPoissonMixedDefectBochner q t) (hasDerivAt_angular_wholeCylinderFlatCircleFirst hα q t)

def wholeCylinderFlatAngularCircleSource {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (q : Source GlobalAngularCylinder α) (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t : ℝ) :
    Source (AddCircle (2*Real.pi)) α :=
  circleDerivativeHolderSource hα1 (wholeCylinderFlatAngularCircle hα q hq t)
    (wholeCylinderFlatAngularHessian q t) (hasDerivAt_angular_wholeCylinderFlatAngularCircle hα q hq t)

def wholeCylinderFlatRobinData {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source GlobalAngularCylinder α) (hq : ∀ t, globalSourceMomentBounded q false 0 t=0)
    (c t : ℝ) : CircleC1Jet α :=
  ⟨(wholeCylinderFlatRadialCircleSource hα hα1.le q t-
      c • wholeCylinderFlatValueCircleSource hα hα1.le q hq t,
    globalPoissonMixedCircleHolderSource hα hα1 q t-
      c • wholeCylinderFlatAngularCircleSource hα hα1.le q hq t),by
    apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
    intro x
    exact (hasDerivAt_angular_wholeCylinderFlatCircleFirst hα q t x).sub
      ((hasDerivAt_angular_wholeCylinderFlatCircle hα q hq t x).const_mul c)⟩


theorem wholeCylinderFlatRobinData_moment {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source GlobalAngularCylinder α) (hq : ∀ t, globalSourceMomentBounded q false 0 t=0)
    (c t : ℝ) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ)
      (sourceToContinuousCLM α (wholeCylinderFlatRobinData hα hα1 q hq c t).val.1)=
      wholeLineFlatGreenFirst ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) t-
        c*wholeLineFlatGreen ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) t := by
  have he : sourceToContinuousCLM α (wholeCylinderFlatRobinData hα hα1 q hq c t).val.1=
      wholeCylinderFlatCircle q true t-c • wholeCylinderFlatCircle q false t := by
    ext θ
    rfl
  rw [he,map_sub,map_smul,wholeCylinderFlatCircle_moment hα q true sine k t,
    wholeCylinderFlatCircle_moment hα q false sine k t]
  rfl

theorem norm_wholeCylinderFlatRobinData_le {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source GlobalAngularCylinder α) (hq : ∀ t, globalSourceMomentBounded q false 0 t=0)
    (c t : ℝ) :
    ‖wholeCylinderFlatRobinData hα hα1 q hq c t‖ ≤
      max
        (max ‖wholeCylinderFlatCircle q true t‖
          (Real.pi^(1-(α : ℝ))*‖globalPoissonMixedDefectBochner q t‖)+
          |c| *max ‖wholeCylinderFlatCircle q false t‖
            (Real.pi^(1-(α : ℝ))*‖wholeCylinderFlatAngularCircle hα q hq t‖))
        (max (globalPoissonDefectBound α) (globalPoissonMixedAngularHolderConstant α)*‖q‖+
          |c| *max ‖wholeCylinderFlatAngularCircle hα q hq t‖
            (Real.pi^(1-(α : ℝ))*‖wholeCylinderFlatAngularHessian q t‖)) := by
  have hR := norm_circleDerivativeHolderSource_le hα1.le
    (wholeCylinderFlatCircle q true t) (globalPoissonMixedDefectBochner q t)
    (hasDerivAt_angular_wholeCylinderFlatCircleFirst hα q t)
  have hF := norm_circleDerivativeHolderSource_le hα1.le
    (wholeCylinderFlatCircle q false t) (wholeCylinderFlatAngularCircle hα q hq t)
    (hasDerivAt_angular_wholeCylinderFlatCircle hα q hq t)
  have hA := norm_circleDerivativeHolderSource_le hα1.le
    (wholeCylinderFlatAngularCircle hα q hq t) (wholeCylinderFlatAngularHessian q t)
    (hasDerivAt_angular_wholeCylinderFlatAngularCircle hα q hq t)
  have hM := norm_globalPoissonMixedCircleHolderSource_le hα hα1 q t
  have hsub (u v : Source (AddCircle (2*Real.pi)) α) :
      ‖u-c • v‖≤‖u‖+|c| *‖v‖ := by
    simpa only [norm_smul,Real.norm_eq_abs] using norm_sub_le u (c • v)
  change max ‖wholeCylinderFlatRadialCircleSource hα hα1.le q t-
      c • wholeCylinderFlatValueCircleSource hα hα1.le q hq t‖
    ‖globalPoissonMixedCircleHolderSource hα hα1 q t-
      c • wholeCylinderFlatAngularCircleSource hα hα1.le q hq t‖≤_
  apply max_le_max
  · exact (hsub _ _).trans (add_le_add hR (mul_le_mul_of_nonneg_left hF (abs_nonneg c)))
  · exact (hsub _ _).trans (add_le_add hM (mul_le_mul_of_nonneg_left hA (abs_nonneg c)))

end Steklov.Realization.Analytic
