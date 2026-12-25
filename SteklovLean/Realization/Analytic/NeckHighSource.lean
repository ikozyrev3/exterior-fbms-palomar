module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import SteklovLean.Realization.Analytic.Holder.CircleHighProjection
public import SteklovLean.Realization.Analytic.Holder.CircleMoments
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! # The actual projected higher source on the finite cylinder
The input remains the full Hölder source. The explicit mean/first-mode
subtraction is continuous with a uniform sup bound and has exactly the
higher Fourier readings. A Hölder-carrier bound for this subtraction and the
general weak PDE are separate obligations.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def angularLowSource {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) (p : AngularCylinder S) : ℝ :=
  values (constantSourceCLM (2 * Real.pi) α q) p.1 +
    values (angularSourceCoefficient q false 1) p.1 * circleCosine (2 * Real.pi) 1 p.2 +
    values (angularSourceCoefficient q true 1) p.1 * circleSine (2 * Real.pi) 1 p.2

def angularHighSource {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) (p : AngularCylinder S) : ℝ :=
  values q p - angularLowSource q p

theorem angularLowSource_eq_circleLowPart {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    angularLowSource q (σ, θ) = circleLowPart (2 * Real.pi) (fun x => values q (σ, x)) θ := by
  unfold angularLowSource
  simp only [angularSourceCoefficient, Bool.false_eq_true, ite_false, ite_true]
  rw [constantSourceCLM_apply, cosineSourceCLM_fourierCoeff, sineSourceCLM_fourierCoeff]
  rfl

theorem angularHighSource_eq_circleHighPart {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    angularHighSource q (σ, θ) = circleHighPart (2 * Real.pi) (fun x => values q (σ, x)) θ := by
  unfold angularHighSource circleHighPart
  rw [angularLowSource_eq_circleLowPart]

theorem continuous_angularLowSource {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) :
    Continuous (angularLowSource q) :=
  ((values (constantSourceCLM (2 * Real.pi) α q)).continuous.comp continuous_fst |>.add
    (((values (angularSourceCoefficient q false 1)).continuous.comp continuous_fst).mul
      ((continuous_circleCosine _ _).comp continuous_snd))).add
    (((values (angularSourceCoefficient q true 1)).continuous.comp continuous_fst).mul
      ((continuous_circleSine _ _).comp continuous_snd))

theorem continuous_angularHighSource {S : ℝ} {α : ℝ≥0} (q : AngularSource S α) :
    Continuous (angularHighSource q) := (values q).continuous.sub (continuous_angularLowSource q)


theorem angularHighSource_fourierCoeff {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (m : ℤ) :
    fourierCoeff (fun θ => (angularHighSource q (σ, θ) : ℂ)) m =
      if m = 0 ∨ m = 1 ∨ m = -1 then 0 else fourierCoeff (fun θ => (values q (σ, θ) : ℂ)) m := by
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => values q (σ, θ)) :=
    (values q).continuous.comp (continuous_const.prodMk continuous_id)
  have heq : (fun θ => (angularHighSource q (σ, θ) : ℂ)) =
      fun θ => (circleHighPart (2 * Real.pi) (fun x => values q (σ, x)) θ : ℂ) := by
    funext θ
    rw [angularHighSource_eq_circleHighPart]
  rw [heq]
  exact fourierCoeff_circleHighPart _ hc m


theorem angularHighSource_moment {S : ℝ} {α : ℝ≥0} (q : AngularSource S α)
    (σ : Set.Icc (-S) S) (sine : Bool) (k : ℕ) :
    angularMoment (2 * Real.pi) (fun θ => angularHighSource q (σ, θ)) sine ((k + 2 : ℕ) : ℤ) =
      angularMoment (2 * Real.pi) (fun θ => values q (σ, θ)) sine ((k + 2 : ℕ) : ℤ) := by
  have hcH : Continuous (fun θ : AddCircle (2 * Real.pi) => angularHighSource q (σ, θ)) :=
    (continuous_angularHighSource q).comp (continuous_const.prodMk continuous_id)
  have hcQ : Continuous (fun θ : AddCircle (2 * Real.pi) => values q (σ, θ)) :=
    (values q).continuous.comp (continuous_const.prodMk continuous_id)
  rw [angularMoment_fourierCoeff (2 * Real.pi) hcH, angularMoment_fourierCoeff (2 * Real.pi) hcQ]
  have hm : ¬(((k + 2 : ℕ) : ℤ) = 0 ∨ ((k + 2 : ℕ) : ℤ) = 1 ∨ ((k + 2 : ℕ) : ℤ) = -1) := by omega
  have hs := angularHighSource_fourierCoeff q σ ((k + 2 : ℕ) : ℤ)
  simp only [hm, ite_false] at hs
  rw [hs]


end Steklov.Realization.Analytic.Neck
