module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherModes
public import SteklovLean.Realization.Analytic.FilledHigherPositiveRegularity

@[expose] public section

/-! Actual coefficient Green modes and frequency estimates for all c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_e3de1ad5_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
theorem hasDerivWithinAt_filledCylinderHigherMode_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherMode hα c d δ f sine n)
      (filledCylinderHigherModeDerivative hα c d δ f sine n t) (Ici a) t := by
  have hnr : 2≤(n : ℝ) := by exact_mod_cast hn
  exact hasDerivWithinAt_filledHigherPotential_positive hnr hc hcritical hδ (by linarith) (by positivity) ht
    (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_frequency_decay hα δ f sine n (by omega) s)

theorem hasDerivWithinAt_filledCylinderHigherModeDerivative_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherModeDerivative hα c d δ f sine n)
      (filledCylinderModeSource hα δ f sine n t+
        ((n : ℝ)^2-2*neckPotential t)*filledCylinderHigherMode hα c d δ f sine n t) (Ici a) t := by
  have hnr : 2≤(n : ℝ) := by exact_mod_cast hn
  exact hasDerivWithinAt_filledHigherPotentialDerivative_positive hnr hc hcritical hδ (by linarith) (by positivity) ht
    (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_frequency_decay hα δ f sine n (by omega) s)

theorem filledCylinderHigherMode_weighted_bound_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    Real.exp (δ*t)*|filledCylinderHigherMode hα c d δ f sine n t|≤
      16*(‖f‖*(Real.pi/(n : ℝ))^(α : ℝ))/(n : ℝ)^2 := by
  exact filledHigherPotential_weighted_frequency_bound_positive (by exact_mod_cast hn) hc hcritical hδ hδ1 (by positivity) ht
    (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_frequency_decay hα δ f sine n (by omega) s)


end Steklov.Realization.Analytic
