module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! # Continuous weak pairings on the actual closed cylinder
The angular integral is normalized Haar; the longitudinal integral is ordinary
Lebesgue on [-S,S]. Both test and operator image use their actual sup norms.
This supplies a limit passage, not a density assertion for smooth tests.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory

/-- Constant continuation in the longitudinal coordinate only. -/
def continuedCylinderMap {S : ℝ} (hS : 0 ≤ S) (f : C(AngularCylinder S, ℝ))
    (σ : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  f (Set.projIcc (-S) S (by linarith) σ, θ)

theorem continuous_continuedCylinderMap {S : ℝ} (hS : 0 ≤ S)
    (f : C(AngularCylinder S, ℝ)) : Continuous (Function.uncurry (continuedCylinderMap hS f)) := by
  exact f.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)


end Steklov.Realization.Analytic.Neck
