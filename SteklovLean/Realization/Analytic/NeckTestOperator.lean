module

public import SteklovLean.Realization.Analytic.Holder.CircleDerivatives
public import SteklovLean.Realization.Analytic.Holder.CircleMoments
public import SteklovLean.Realization.Analytic.NeckHigherODE

@[expose] public section

/-! # Classical cylinder Jacobi operator on actual separated tests
The angular second derivative is computed from the circle characters. Thus
the scalar mode operator in the weak identity is the genuine coordinate
cylinder operator on the separated test, with the exact frequency factor.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem realAngularMode_second_deriv (sine : Bool) (n : ℤ) (θ : ℝ) :
    deriv (deriv (fun t : ℝ => realAngularMode (2 * Real.pi) sine n (t : AddCircle (2 * Real.pi)))) θ =
      -(n : ℝ) ^ 2 * realAngularMode (2 * Real.pi) sine n (θ : AddCircle (2 * Real.pi)) := by
  cases sine
  · have hd : deriv (fun t : ℝ => circleCosine (2 * Real.pi) n (t : AddCircle (2 * Real.pi))) =
        fun t : ℝ => -(n : ℝ) * circleSine (2 * Real.pi) n (t : AddCircle (2 * Real.pi)) :=
      funext fun t => (hasDerivAt_unitCircleCosine n t).deriv
    change deriv (deriv (fun t : ℝ => circleCosine (2 * Real.pi) n (t : AddCircle (2 * Real.pi)))) θ = _
    rw [hd, ((hasDerivAt_unitCircleSine n θ).const_mul (-(n : ℝ))).deriv]
    change -(n : ℝ) * ((n : ℝ) * circleCosine (2 * Real.pi) n (θ : AddCircle (2 * Real.pi))) = _
    unfold realAngularMode
    simp only [Bool.false_eq_true, ite_false]
    ring
  · have hd : deriv (fun t : ℝ => circleSine (2 * Real.pi) n (t : AddCircle (2 * Real.pi))) =
        fun t : ℝ => (n : ℝ) * circleCosine (2 * Real.pi) n (t : AddCircle (2 * Real.pi)) :=
      funext fun t => (hasDerivAt_unitCircleSine n t).deriv
    change deriv (deriv (fun t : ℝ => circleSine (2 * Real.pi) n (t : AddCircle (2 * Real.pi)))) θ = _
    rw [hd, ((hasDerivAt_unitCircleCosine n θ).const_mul (n : ℝ)).deriv]
    unfold realAngularMode
    simp only [ite_true]
    ring

def cylinderJacobi (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun σ : ℝ => f (σ, p.2))) p.1 +
    deriv (deriv (fun θ : ℝ => f (p.1, θ))) p.2 + 2 * neckPotential p.1 * f p

def separatedNeckTest (φ : ℝ → ℝ) (sine : Bool) (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  φ p.1 * realAngularMode (2 * Real.pi) sine n (p.2 : AddCircle (2 * Real.pi))

theorem cylinderJacobi_separated_test (φ : ℝ → ℝ) (sine : Bool) (n : ℤ) (σ θ : ℝ) :
    cylinderJacobi (separatedNeckTest φ sine n) (σ, θ) =
      modeJacobi (n : ℝ) φ σ * realAngularMode (2 * Real.pi) sine n (θ : AddCircle (2 * Real.pi)) := by
  unfold cylinderJacobi separatedNeckTest
  simp only [deriv_mul_const_field', deriv_mul_const_field, deriv_const_mul_field', deriv_const_mul_field]
  rw [realAngularMode_second_deriv]
  unfold modeJacobi
  ring


end Steklov.Realization.Analytic.Neck
