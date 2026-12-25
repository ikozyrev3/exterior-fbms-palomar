module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveModes
public import SteklovLean.Realization.Analytic.FilledCylinderRadialDerivative

@[expose] public section

/-! Exact Robin derivative of every original higher coefficient for c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
theorem filledCylinderWeightedModeDerivative_boundary_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hw : zeroField a=c)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) :
    filledCylinderWeightedModeDerivative hα c d δ f sine n a=
      (δ+c)*(Real.exp (δ*a)*filledCylinderHigherMode hα c d δ f sine n a) := by
  have hnr : 2≤(n : ℝ) := by exact_mod_cast hn
  have hR := (hasDerivWithinAt_filledHigherPotential_robin_positive hnr hc hcritical hδ (by linarith)
    (show 0≤2*‖f‖ by positivity) hw (continuous_filledCylinderModeSource hα δ f sine n)
    (fun t _ => filledCylinderModeSource_decay hα δ f sine n t)).derivWithin (uniqueDiffWithinAt_Ici a)
  change derivWithin (filledCylinderHigherMode hα c d δ f sine n) (Ici a) a=
    c*filledCylinderHigherMode hα c d δ f sine n a at hR
  have hD := (hasDerivWithinAt_filledCylinderHigherMode_positive hα hc hcritical hδ hδ1 f sine n hn le_rfl).derivWithin
    (uniqueDiffWithinAt_Ici a)
  have heq : filledCylinderHigherModeDerivative hα c d δ f sine n a=
      c*filledCylinderHigherMode hα c d δ f sine n a := by linarith only [hR,hD]
  unfold filledCylinderWeightedModeDerivative
  rw [heq]
  ring


end Steklov.Realization.Analytic
