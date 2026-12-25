module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedGreen
public import SteklovLean.Realization.Analytic.WholeCylinderFlatAngularHessian

@[expose] public section

/-! Actual angular first curve and its genuine radial derivative. The
reverse mixed derivative is reconstructed from moments, not assumed by
commuting derivatives before joint regularity has been established. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_ba67bb4a_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def wholeCylinderFlatAngularCircle {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α)
    (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t : ℝ) :
    C(AddCircle (2*Real.pi),ℝ) :=
  zeroMeanCirclePrimitive (wholeCylinderFlatAngularHessian q t)
    (wholeCylinderFlatAngularHessian_mean_zero hα q t (hq t))

theorem hasDerivAt_angular_wholeCylinderFlatCircle {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α)
    (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => wholeCylinderFlatCircle q false t (y : AddCircle (2*Real.pi)))
      (wholeCylinderFlatAngularCircle hα q hq t (x : AddCircle (2*Real.pi))) x :=
  hasDerivAt_circleMap_of_second_moments _ _ (wholeCylinderFlatCircle_mean_zero hα q t)
    (wholeCylinderFlatAngularHessian_mean_zero hα q t (hq t))
    (wholeCylinderFlatAngularHessian_moment hα q t) x

theorem hasDerivAt_angular_wholeCylinderFlatAngularCircle {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => wholeCylinderFlatAngularCircle hα q hq t (y : AddCircle (2*Real.pi)))
      (wholeCylinderFlatAngularHessian q t (x : AddCircle (2*Real.pi))) x :=
  hasDerivAt_zeroMeanCirclePrimitive _ _ x

theorem wholeCylinderFlatAngularCircle_moment {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (hq : ∀ t, globalSourceMomentBounded q false 0 t=0)
    (t : ℝ) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (wholeCylinderFlatAngularCircle hα q hq t)=
      (if sine then -(n : ℝ) else (n : ℝ))*
        continuousAngularMomentCLM (!sine) (n : ℤ) (wholeCylinderFlatCircle q false t) := by
  exact_mod_cast angularMoment_coordinate_derivative _ _
    (hasDerivAt_angular_wholeCylinderFlatCircle hα q hq t) sine (n : ℤ)

theorem continuous_globalPoissonMixedDefectBochner_circle {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α) :
    Continuous (globalPoissonMixedDefectBochner q) := by
  let F : C(GlobalAngularCylinder,ℝ) := ⟨fun p => globalPoissonMixedDefectIntegral q p.1 p.2,
    continuous_globalPoissonMixedDefectIntegral hα q⟩
  have he : globalPoissonMixedDefectBochner q=F.curry := by
    funext t
    ext θ
    exact globalPoissonMixedDefectBochner_value hα q t θ
  rw [he]
  exact F.curry.continuous

theorem hasDerivAt_radial_wholeCylinderFlatAngularCircle {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t : ℝ) :
    HasDerivAt (wholeCylinderFlatAngularCircle hα q hq)
      (globalPoissonMixedDefectBochner q t) t := by
  apply hasDerivAt_circleMap_of_momentDerivatives
    (a := t-1) (b := t+1) (by constructor <;> linarith)
    _ _ (continuous_globalPoissonMixedDefectBochner_circle hα q)
  intro x _ sine n
  have he : (fun y => continuousAngularMomentCLM sine (n : ℤ)
      (wholeCylinderFlatAngularCircle hα q hq y)) =
      fun y => (if sine then -(n : ℝ) else (n : ℝ))*
        continuousAngularMomentCLM (!sine) (n : ℤ) (wholeCylinderFlatCircle q false y) :=
    funext (fun y => wholeCylinderFlatAngularCircle_moment hα q hq y sine n)
  rw [he]
  cases n with
  | zero =>
    simp only [Nat.cast_zero]
    rw [globalPoissonMixedDefectBochner_zero_mode hα]
    simpa using hasDerivAt_const x (0 : ℝ)
  | succ k =>
    simp_rw [wholeCylinderFlatCircle_moment hα q false (!sine) k]
    rw [globalPoissonMixedDefectBochner_moment_eq_GreenFirst hα q x sine (by omega)]
    exact (hasDerivAt_wholeLineFlatGreen (by positivity) _ x).const_mul _


end Steklov.Realization.Analytic
