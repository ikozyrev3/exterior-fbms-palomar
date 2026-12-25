module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreOperatorReading
public import SteklovLean.Realization.Analytic.FilledDoublingParameters

@[expose] public section

/-! Physical centre coordinates restricted to the actual closed filled end.
The disk condition uses the Euclidean sum of squares, not the product norm. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set
local instance localInstance_403c81f0_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledDoublingCentreEndDomain (d k : ℝ) (base : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | filledDoublingA d≤(filledDoublingCentreCover k base z).1}

theorem mem_filledDoublingCentreEndDomain_iff {d k : ℝ} (hk : 0<k)
    (base z : ℝ × ℝ) :
    z∈filledDoublingCentreEndDomain d k base ↔ k*(filledDoublingA d-base.1)≤z.1 := by
  change filledDoublingA d≤base.1+z.1/k ↔ _
  have he : filledDoublingA d≤base.1+z.1/k ↔ filledDoublingA d-base.1≤z.1/k := by
    constructor <;> intro h <;> linarith
  rw [he,le_div_iff₀ hk]
  constructor <;> intro h <;> nlinarith


end Steklov.Realization.Analytic
