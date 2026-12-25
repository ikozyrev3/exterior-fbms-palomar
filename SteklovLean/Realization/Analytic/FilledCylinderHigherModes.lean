module

public import SteklovLean.Realization.Analytic.FilledCylinderFourierDecay
public import SteklovLean.Realization.Analytic.FilledHigherDerivativeBounds

@[expose] public section

/-! Actual higher Green modes of a genuine full half-cylinder Holder source.
Frequency decay comes from the source's actual Fourier coefficients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck

def filledCylinderHigherMode {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) : ℝ → ℝ :=
  filledHigherPotential (n : ℝ) c d a (filledCylinderModeSource hα δ f sine n)

def filledCylinderHigherModeDerivative {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) : ℝ → ℝ :=
  filledHigherPotentialDerivative (n : ℝ) c d a (filledCylinderModeSource hα δ f sine n)

theorem hasDerivWithinAt_filledCylinderHigherMode {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherMode hα c d δ f sine n)
      (filledCylinderHigherModeDerivative hα c d δ f sine n t) (Ici a) t := by
  have hnr : 2≤(n : ℝ) := by exact_mod_cast hn
  exact hasDerivWithinAt_filledHigherPotential hnr hc hd hδ (by linarith) (by positivity) ht
    (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_frequency_decay hα δ f sine n (by omega) s)

theorem hasDerivWithinAt_filledCylinderHigherModeDerivative {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderHigherModeDerivative hα c d δ f sine n)
      (filledCylinderModeSource hα δ f sine n t+
        ((n : ℝ)^2-2*neckPotential t)*filledCylinderHigherMode hα c d δ f sine n t) (Ici a) t := by
  have hnr : 2≤(n : ℝ) := by exact_mod_cast hn
  exact hasDerivWithinAt_filledHigherPotentialDerivative hnr hc hd hδ (by linarith) (by positivity) ht
    (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_frequency_decay hα δ f sine n (by omega) s)

theorem filledCylinderHigherMode_weighted_bound {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    Real.exp (δ*t)*|filledCylinderHigherMode hα c d δ f sine n t|≤
      16*(‖f‖*(Real.pi/(n : ℝ))^(α : ℝ))/(n : ℝ)^2 := by
  exact filledHigherPotential_weighted_frequency_bound (by exact_mod_cast hn) hc hd hδ hδ1 (by positivity) ht
    (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_frequency_decay hα δ f sine n (by omega) s)


end Steklov.Realization.Analytic
