module

public import SteklovLean.Realization.Analytic.Holder.CircleSecondDerivativeFromMoments
public import SteklovLean.Realization.Analytic.WholeCylinderFlatRadialDerivatives

@[expose] public section

/-! Actual angular second derivative of the flat circle solution for a
source with zero angular mean. The Hessian is the source minus its actual
radial Hessian; the periodic primitive is identified by Fourier uniqueness. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_79969880_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def wholeCylinderFlatAngularHessian {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (t : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  globalSourceAngularSlice q t-globalSymmetricPoissonDefect q t

theorem wholeCylinderFlatAngularHessian_moment {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (t : ℝ) (sine : Bool) (n : ℕ) (hn : 0<n) :
    continuousAngularMomentCLM sine (n : ℤ) (wholeCylinderFlatAngularHessian q t) =
      -(n : ℝ)^2*continuousAngularMomentCLM sine (n : ℤ) (wholeCylinderFlatCircle q false t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [wholeCylinderFlatAngularHessian,map_sub,
    wholeCylinderFlatCircle_moment hα q false sine k t,
    globalSymmetricPoissonDefect_moment_eq_second_deriv hα q t sine (by omega)]
  have he : deriv (wholeLineFlatGreen ((k+1 : ℕ) : ℝ)
      (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ))) =
      wholeLineFlatGreenFirst ((k+1 : ℕ) : ℝ)
        (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) :=
    funext (fun x => (hasDerivAt_wholeLineFlatGreen (by positivity) _ x).deriv)
  rw [he,(hasDerivAt_wholeLineFlatGreenFirst (by positivity) _ t).deriv]
  change globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ) t -
    (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ) t + _)=_
  simp only [Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem wholeCylinderFlatAngularHessian_mean_zero {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α) (t : ℝ)
    (hq : globalSourceMomentBounded q false 0 t=0) :
    (∫ θ, wholeCylinderFlatAngularHessian q t θ ∂AddCircle.haarAddCircle)=0 := by
  have hm : continuousAngularMomentCLM false 0 (wholeCylinderFlatAngularHessian q t)=0 := by
    rw [wholeCylinderFlatAngularHessian,map_sub,globalSymmetricPoissonDefect_zero_mode hα]
    exact sub_eq_zero.mpr hq
  change angularMoment (2*Real.pi) (wholeCylinderFlatAngularHessian q t) false 0=0 at hm
  simpa only [angularMoment,realAngularMode,
    Bool.false_eq_true,ite_false,circleCosine,fourier_zero,Complex.one_re,one_mul] using hm

theorem wholeCylinderFlatCircle_mean_zero {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α) (t : ℝ) :
    (∫ θ, wholeCylinderFlatCircle q false t θ ∂AddCircle.haarAddCircle)=0 := by
  have hm := wholeCylinderFlatCircle_moment_zero hα q false false t
  change angularMoment (2*Real.pi) (wholeCylinderFlatCircle q false t) false 0=0 at hm
  simpa only [angularMoment,realAngularMode,
    Bool.false_eq_true,ite_false,circleCosine,fourier_zero,Complex.one_re,one_mul] using hm

theorem wholeCylinderFlatCircle_second_angular {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α) (t : ℝ)
    (hq : globalSourceMomentBounded q false 0 t=0) (x : ℝ) :
    deriv (deriv (fun y : ℝ => wholeCylinderFlatCircle q false t
      (y : AddCircle (2*Real.pi)))) x =
      values q (t,(x : AddCircle (2*Real.pi)))-
        globalSymmetricPoissonDefect q t (x : AddCircle (2*Real.pi)) :=
  circleMap_second_deriv_of_moments _ _ (wholeCylinderFlatCircle_mean_zero hα q t)
    (wholeCylinderFlatAngularHessian_mean_zero hα q t hq)
    (wholeCylinderFlatAngularHessian_moment hα q t) x


end Steklov.Realization.Analytic
