module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.CircleMomentRadialDerivative
public import SteklovLean.Realization.Analytic.NeckTestOperator

@[expose] public section

/-! # Actual classical cylinder fields and their modal Jacobi equations
Only continuous fields and genuine pure coordinate derivative identities are
packaged. No PDE, boundary condition, or desired uniqueness is a field.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

structure ClassicalCylinderField where
  value : C(ℝ × AddCircle (2 * Real.pi), ℝ)
  radial : C(ℝ × AddCircle (2 * Real.pi), ℝ)
  radial2 : C(ℝ × AddCircle (2 * Real.pi), ℝ)
  angular : C(ℝ × AddCircle (2 * Real.pi), ℝ)
  angular2 : C(ℝ × AddCircle (2 * Real.pi), ℝ)
  radial_deriv : ∀ θ t, HasDerivAt (fun x : ℝ => value (x, θ)) (radial (t, θ)) t
  radial2_deriv : ∀ θ t, HasDerivAt (fun x : ℝ => radial (x, θ)) (radial2 (t, θ)) t
  angular_deriv : ∀ (t θ : ℝ), HasDerivAt (fun x : ℝ => value (t, (x : AddCircle (2 * Real.pi))))
    (angular (t, (θ : AddCircle (2 * Real.pi)))) θ
  angular2_deriv : ∀ (t θ : ℝ), HasDerivAt (fun x : ℝ => angular (t, (x : AddCircle (2 * Real.pi))))
    (angular2 (t, (θ : AddCircle (2 * Real.pi)))) θ

def classicalCylinderJacobiSlice (f : ClassicalCylinderField) (t : ℝ) : C(AddCircle (2 * Real.pi), ℝ) :=
  cylinderCircleSlice f.radial2 t + cylinderCircleSlice f.angular2 t +
    (2 * neckPotential t) • cylinderCircleSlice f.value t

theorem classicalCylinderJacobiSlice_lift (f : ClassicalCylinderField) (t θ : ℝ) :
    classicalCylinderJacobiSlice f t (θ : AddCircle (2 * Real.pi)) =
      cylinderJacobi (fun p : ℝ × ℝ => f.value (p.1, (p.2 : AddCircle (2 * Real.pi)))) (t, θ) := by
  have hr : deriv (fun x : ℝ => f.value (x, (θ : AddCircle (2 * Real.pi)))) =
      fun x => f.radial (x, (θ : AddCircle (2 * Real.pi))) :=
    funext fun x => (f.radial_deriv _ x).deriv
  have ha : deriv (fun x : ℝ => f.value (t, (x : AddCircle (2 * Real.pi)))) =
      fun x : ℝ => f.angular (t, (x : AddCircle (2 * Real.pi))) :=
    funext fun x => (f.angular_deriv t x).deriv
  unfold cylinderJacobi
  dsimp only
  rw [hr, ha, (f.radial2_deriv _ t).deriv, (f.angular2_deriv t θ).deriv]
  rfl


end Steklov.Realization.Analytic.Neck
