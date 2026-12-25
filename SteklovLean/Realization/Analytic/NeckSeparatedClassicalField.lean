module

public import SteklovLean.Realization.Analytic.Holder.FiniteCircleHolder
public import SteklovLean.Realization.Analytic.NeckClassicalCylinderField

@[expose] public section

/-! # Genuine classical fields from arbitrary scalar profiles and a circle mode
The scalar first/second derivatives are actual identities. No PDE is an input.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def separatedCylinderMap (U : C(ℝ, ℝ)) (sine : Bool) (n : ℕ) : C(ℝ × AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun p => U p.1 * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2,
    (U.continuous.comp continuous_fst).mul ((continuous_realAngularMode sine _).comp continuous_snd)⟩

def separatedClassicalCylinderField (U V W : C(ℝ, ℝ))
    (hU : ∀ t, HasDerivAt U (V t) t) (hV : ∀ t, HasDerivAt V (W t) t)
    (sine : Bool) (n : ℕ) : ClassicalCylinderField where
  value := separatedCylinderMap U sine n
  radial := separatedCylinderMap V sine n
  radial2 := separatedCylinderMap W sine n
  angular := (if sine then (n : ℝ) else -(n : ℝ)) • separatedCylinderMap U (!sine) n
  angular2 := (-(n : ℝ)^2) • separatedCylinderMap U sine n
  radial_deriv θ t := by
    simpa only [separatedCylinderMap, ContinuousMap.coe_mk] using!
      (hU t).mul_const (realAngularMode (2 * Real.pi) sine (n : ℤ) θ)
  radial2_deriv θ t := by
    simpa only [separatedCylinderMap, ContinuousMap.coe_mk] using!
      (hV t).mul_const (realAngularMode (2 * Real.pi) sine (n : ℤ) θ)
  angular_deriv t θ := by
    convert! (hasDerivAt_realAngularMode sine n θ).const_mul (U t) using 1
    change (if sine then (n : ℝ) else -(n : ℝ)) * (U t * _) =
      U t * ((if sine then (n : ℝ) else -(n : ℝ)) * _)
    ring
  angular2_deriv t θ := by
    convert! ((hasDerivAt_realAngularMode (!sine) n θ).const_mul (U t)).const_mul
      (if sine then (n : ℝ) else -(n : ℝ)) using 1
    change -(n : ℝ)^2 * (U t * _) = (if sine then (n : ℝ) else -(n : ℝ)) *
        (U t * ((if !sine then (n : ℝ) else -(n : ℝ)) * _))
    cases sine <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem separatedClassicalCylinderField_jacobi (U V W : C(ℝ, ℝ))
    (hU : ∀ t, HasDerivAt U (V t) t) (hV : ∀ t, HasDerivAt V (W t) t)
    (sine : Bool) (n : ℕ) (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    classicalCylinderJacobiSlice (separatedClassicalCylinderField U V W hU hV sine n) t θ =
      (W t + (2 * neckPotential t - (n : ℝ)^2) * U t) * realAngularMode (2 * Real.pi) sine (n : ℤ) θ := by
  change W t * _ + (-(n : ℝ)^2) * (U t * _) + (2 * neckPotential t) * (U t * _) = _
  ring

end Steklov.Realization.Analytic.Neck
