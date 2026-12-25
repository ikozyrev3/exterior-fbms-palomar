module

public import SteklovLean.Realization.Analytic.NeckTestOperator

@[expose] public section

/-! # Additivity of the actual coordinate Jacobi operator
Pure first derivatives exist locally and their derivatives exist at the
point. These hypotheses are regularity, not a supplied PDE conclusion.
-/
open scoped Topology
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem cylinderJacobi_add_of_pure_derivatives (F G : ℝ × ℝ → ℝ) (t θ : ℝ)
    (hrF : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun y => F (y, θ)) x)
    (hrG : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun y => G (y, θ)) x)
    (hrrF : DifferentiableAt ℝ (deriv (fun y => F (y, θ))) t)
    (hrrG : DifferentiableAt ℝ (deriv (fun y => G (y, θ))) t)
    (haF : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (fun y => F (t, y)) x)
    (haG : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (fun y => G (t, y)) x)
    (haaF : DifferentiableAt ℝ (deriv (fun y => F (t, y))) θ)
    (haaG : DifferentiableAt ℝ (deriv (fun y => G (t, y))) θ) :
    cylinderJacobi (fun p => F p + G p) (t, θ) = cylinderJacobi F (t, θ) + cylinderJacobi G (t, θ) := by
  have hr : deriv (fun y => F (y, θ) + G (y, θ)) =ᶠ[𝓝 t]
      (fun x => deriv (fun y => F (y, θ)) x + deriv (fun y => G (y, θ)) x) := by
    filter_upwards [hrF, hrG] with x hxF hxG
    exact deriv_add hxF hxG
  have ha : deriv (fun y => F (t, y) + G (t, y)) =ᶠ[𝓝 θ]
      (fun x => deriv (fun y => F (t, y)) x + deriv (fun y => G (t, y)) x) := by
    filter_upwards [haF, haG] with x hxF hxG
    exact deriv_add hxF hxG
  have hrr := ((hrrF.hasDerivAt.add hrrG.hasDerivAt).congr_of_eventuallyEq hr).deriv
  have haa := ((haaF.hasDerivAt.add haaG.hasDerivAt).congr_of_eventuallyEq ha).deriv
  unfold cylinderJacobi
  change deriv (deriv (fun y => F (y, θ) + G (y, θ))) t +
    deriv (deriv (fun y => F (t, y) + G (t, y))) θ + 2 * neckPotential t * (F (t, θ) + G (t, θ)) = _
  rw [hrr, haa]
  ring

end Steklov.Realization.Analytic.Neck
