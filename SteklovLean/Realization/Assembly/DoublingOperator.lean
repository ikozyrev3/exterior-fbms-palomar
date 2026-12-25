module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.Interface.ForceProfileCutoff
public import SteklovLean.Realization.Assembly.DoublingFamily

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The operator of every doubling of the common families

`matched_operator` and `genusZero_operator` of the full development state prop:operator for surfaces which they construct themselves. Here the same
conclusions are stated for every member of the common families; all constants are chosen before `d` and before the forces. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Set Filter Function Metric
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck
open Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_9733fb36_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A cutoff `ForceProfileCutoff` satisfies the conditions on the force profile in the modules `Realization.Finite` and `Realization.Flux`. -/
theorem profile_cutoff (χ : ForceProfileCutoff) : profile χ.χ :=
  ⟨χ.smooth,χ.even,χ.tsupport_subset,χ.nonneg,force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero⟩


end SteklovLean.Realization.Assembly
