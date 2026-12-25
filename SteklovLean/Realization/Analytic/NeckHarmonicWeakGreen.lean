module

public import SteklovLean.Realization.Analytic.NeckHarmonicDirichlet

@[expose] public section

/-! # Second Green identities of actual homogeneous harmonic heights
Joint tests have genuine derivative data. Both value and radial derivative
vanish at the two ends; no boundary condition is imposed on the height.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory


def harmonicDirichletSecond (n : ℕ) (S a b : ℝ) (sine : Bool) : C(ℝ × AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun p => ((n : ℝ) ^ 2 - 2 * neckPotential p.1) * harmonicDirichlet n S a b sine p, by
    have hp : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => neckPotential p.1) :=
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_neckPotential t).continuousAt).comp continuous_fst
    exact (continuous_const.sub (continuous_const.mul hp)).mul (harmonicDirichlet n S a b sine).continuous⟩

theorem harmonicDirichlet_radial_second (n : ℕ) (S a b : ℝ) (sine : Bool)
    (θ : AddCircle (2 * Real.pi)) (t : ℝ) :
    HasDerivAt (fun x : ℝ => harmonicDirichletRadial n S a b sine (x, θ))
      (harmonicDirichletSecond n S a b sine (t, θ)) t := by
  apply ((hasDerivAt_modeDirichletDerivative (n : ℝ) S a b t).mul_const
    (realAngularMode (2 * Real.pi) sine (n : ℤ) θ)).congr_deriv
  change (((n : ℝ) ^ 2 - 2 * neckPotential t) * modeDirichlet (n : ℝ) S a b t) *
    realAngularMode (2 * Real.pi) sine (n : ℤ) θ =
    ((n : ℝ) ^ 2 - 2 * neckPotential t) * (modeDirichlet (n : ℝ) S a b t *
      realAngularMode (2 * Real.pi) sine (n : ℤ) θ)
  ring


end Steklov.Realization.Analytic.Neck
