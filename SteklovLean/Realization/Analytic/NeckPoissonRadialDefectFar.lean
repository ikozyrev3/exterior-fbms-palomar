module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckHolderSliceReadings

@[expose] public section

/-! Length-independent exponential control of genuine far radial defect integrals. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_ca2a7d7c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_neckSourceAngularSlice_le {S : ℝ} {α : ℝ≥0}
    (q : Source (AngularCylinder S) α) (t : Icc (-S) S) : ‖neckSourceAngularSliceCLM α t q‖ ≤ ‖q‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg q)).mpr
  intro θ
  exact abs_values_le_norm q (t,θ)


end Steklov.Realization.Analytic.Neck
