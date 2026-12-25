module

public import SteklovLean.Realization.Analytic.FilledJacobiLocalization

@[expose] public section

/-! A genuine bounded Robin-to-Neumann multiplier on every closed end.
The exponential is normalized at the actual endpoint, so no exp(c*a)
loss occurs. The forward map is global; no bounded global inverse is claimed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck


def filledNeumannDriftJacobiSource {a : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (c : ℝ) (U : FilledC2HolderJet a α) : FilledCylinderSource a α :=
  filledJetJacobiSource hα1 U+(2*c) • U.val 1+(c^2) • U.val 0


end Steklov.Realization.Analytic
