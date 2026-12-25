module

public import SteklovLean.Realization.Analytic.Holder.CircleMoments
public import SteklovLean.Realization.Analytic.NeckAngularReading

@[expose] public section

/-! # Weak Jacobi identities for actual separated higher-mode tests
The height and source are integrated with normalized angular Haar measure and
ordinary longitudinal Lebesgue measure. Constant continuation only expresses
closed-neck functions in interval integrals. This proves separated higher-mode
tests, not density of such tests in all compactly supported 2D test functions.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem higherAngularMoment_eq {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (sine : Bool) (k : ℕ) :
    angularMoment (2 * Real.pi) (fun θ => higherAngularSum hS.le q (σ, θ)) sine ((k + 2 : ℕ) : ℤ) =
      angularParticularMode hS.le q sine (k + 2) σ / 2 := by
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => higherAngularSum hS.le q (σ, θ)) :=
    (continuous_higherAngularSum hS q).comp (continuous_const.prodMk continuous_id)
  rw [angularMoment_fourierCoeff (2 * Real.pi) hc sine]
  change (if sine then -(higherAngularCoefficient hS.le q σ ((k + 2 : ℕ) : ℤ)).im else
    (higherAngularCoefficient hS.le q σ ((k + 2 : ℕ) : ℤ)).re) = _
  cases sine
  · have h := (higherAngularCoefficient_real_parts hS q σ k).1
    change (higherAngularCoefficient hS.le q σ ((k + 2 : ℕ) : ℤ)).re = _
    linarith only [h]
  · have h := (higherAngularCoefficient_real_parts hS q σ k).2
    change -(higherAngularCoefficient hS.le q σ ((k + 2 : ℕ) : ℤ)).im = _
    linarith only [h]

theorem sourceAngularMoment_eq {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (sine : Bool) (n : ℕ) :
    angularMoment (2 * Real.pi) (fun θ => values q (σ, θ)) sine (n : ℤ) =
      values (angularSourceCoefficient q sine n) σ / 2 := by
  cases sine
  · change (∫ θ, circleCosine (2 * Real.pi) (n : ℤ) θ * values q (σ, θ) ∂AddCircle.haarAddCircle) =
      values (cosineSourceCLM (2 * Real.pi) α (n : ℤ) q) σ / 2
    rw [cosineSourceCLM_apply]
    ring
  · change (∫ θ, circleSine (2 * Real.pi) (n : ℤ) θ * values q (σ, θ) ∂AddCircle.haarAddCircle) =
      values (sineSourceCLM (2 * Real.pi) α (n : ℤ) q) σ / 2
    rw [sineSourceCLM_apply]
    ring


def continuedHigherAngularHeight {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (q : AngularSource S α)
    (σ : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  extendNeckSource hS (fun t => higherAngularSum hS q (t, θ)) σ


end Steklov.Realization.Analytic.Neck
