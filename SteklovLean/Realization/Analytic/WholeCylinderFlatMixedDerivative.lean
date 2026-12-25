module

public import SteklovLean.Realization.Analytic.NeckCircleAngularDerivativeFromMoments
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedGreen
public import SteklovLean.Realization.Analytic.WholeCylinderFlatRadialDerivatives

@[expose] public section

/-! The angular derivative of the actual radial derivative is the genuine
mixed Poisson integral. This reconstructs a derivative of the actual field,
without assuming convergence of a twice differentiated Fourier series. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_6bb85e93_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem hasDerivAt_angular_wholeCylinderFlatCircleFirst {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => wholeCylinderFlatCircle q true t (y : AddCircle (2*Real.pi)))
      (globalPoissonMixedDefectBochner q t (x : AddCircle (2*Real.pi))) x := by
  apply hasDerivAt_circleLift_of_moments
  intro sine n
  cases n with
  | zero =>
    simp only [Nat.cast_zero, globalPoissonMixedDefectBochner_zero_mode hα]
    cases sine <;> simp
  | succ k =>
    rw [globalPoissonMixedDefectBochner_moment_eq_GreenFirst hα q t sine (by omega),
      wholeCylinderFlatCircle_moment hα q true (!sine) k t]
    rfl


end Steklov.Realization.Analytic
