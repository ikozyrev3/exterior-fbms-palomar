module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonContinuous
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonJet

@[expose] public section

/-! # Uniform boundary attainment for all angular Poisson jet components
All exponents are allowed. The convergence is in the continuous norms of
value, first derivative and second derivative, not the top Hölder norm.
-/
noncomputable section
open scoped Topology NNReal
namespace Steklov.Realization.Analytic.Holder
open Filter
local instance localInstance_c3a33b7f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem circlePoissonC2Jet_value_map {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {α : ℝ≥0} (f : CircleC2Jet α) :
    (circlePoissonC2Jet hr0 hr1 f).val.1 = circlePoissonContinuousCLM hr0 hr1 f.val.1 := by
  ext x
  rfl

theorem circlePoissonC2Jet_first_map {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {α : ℝ≥0} (f : CircleC2Jet α) :
    (circlePoissonC2Jet hr0 hr1 f).val.2.1 = circlePoissonContinuousCLM hr0 hr1 f.val.2.1 := by
  ext x
  rfl


end Steklov.Realization.Analytic.Holder
