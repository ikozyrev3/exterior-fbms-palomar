module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreOperatorReading
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobi

@[expose] public section

/-! Global article-conjugated operator in physical centre coordinates. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledDoublingCentreNativeGlobalPhysicalOperator {d k : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (base : ℝ × ℝ) (u : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  let p := filledDoublingCentreCover k base z
  (filledDoublingScale d p.1/k)^2*filledDoublingNativeGlobalConjugatedJacobi hd0 hd
    (fun q => u (filledDoublingCentreCoordinates k base q)) p


end Steklov.Realization.Analytic
