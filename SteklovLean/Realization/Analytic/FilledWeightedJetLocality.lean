module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledCylinderSource

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Pointwise locality of the differentiated weighted coordinates. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledSource_sub_value {a : ℝ} {α : ℝ≥0}
    (f g : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (f-g) p=values f p-values g p := rfl


end Steklov.Realization.Analytic
