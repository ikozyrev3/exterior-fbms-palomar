module

public import SteklovLean.Realization.Analytic.NeckAngularReading
public import SteklovLean.Realization.Analytic.NeckHighSource

@[expose] public section

/-! # The proved closed test space for the higher-source equation
The generators are actual C² separated tests with zero longitudinal boundary
values, paired with their classical Jacobi images. The weak identity holds on
the sup-norm closure of their finite span. Identifying this closure with all
appropriate smooth tests remains a separate density theorem.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def higherAngularHeightMap {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α) :
    C(AngularCylinder S, ℝ) := ⟨higherAngularSum hS.le q, continuous_higherAngularSum hS q⟩


theorem higherAngularHeight_low_moment {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (q : AngularSource S α) (σ : Set.Icc (-S) S) (sine : Bool) (n : ℕ) (hn : n < 2) :
    angularMoment (2 * Real.pi) (fun θ => higherAngularSum hS.le q (σ, θ)) sine (n : ℤ) = 0 := by
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => higherAngularSum hS.le q (σ, θ)) :=
    (continuous_higherAngularSum hS q).comp (continuous_const.prodMk continuous_id)
  rw [angularMoment_fourierCoeff (2 * Real.pi) hc]
  change (if sine then -(higherAngularCoefficient hS.le q σ (n : ℤ)).im else
    (higherAngularCoefficient hS.le q σ (n : ℤ)).re) = 0
  rw [higherAngularCoefficient_low hS q σ n hn]
  cases sine <;> simp

theorem angularHighSource_low_moment {S : ℝ} {α : ℝ≥0}
    (q : AngularSource S α) (σ : Set.Icc (-S) S) (sine : Bool) (n : ℕ) (hn : n < 2) :
    angularMoment (2 * Real.pi) (fun θ => angularHighSource q (σ, θ)) sine (n : ℤ) = 0 := by
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => angularHighSource q (σ, θ)) :=
    (continuous_angularHighSource q).comp (continuous_const.prodMk continuous_id)
  rw [angularMoment_fourierCoeff (2 * Real.pi) hc, angularHighSource_fourierCoeff]
  have hn' : (n : ℤ) = 0 ∨ (n : ℤ) = 1 ∨ (n : ℤ) = -1 := by omega
  simp only [hn', ite_true]
  cases sine <;> simp


end Steklov.Realization.Analytic.Neck
