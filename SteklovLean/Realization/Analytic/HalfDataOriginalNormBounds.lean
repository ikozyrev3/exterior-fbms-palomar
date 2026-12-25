module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroC2

@[expose] public section

/-! Original HALF-data norm bounds for the existing metric size and cut
value error. Absolute values only make scalar coefficients nonnegative;
there is no extra radius power or geometric smallness hypothesis. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_64db14ca_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_halfMeanZeroC2_even_extension_le {α : ℝ≥0} (F : HalfMeanZeroC2Jet α) :
    ‖(halfNeumannC2EvenExtension F.val).val‖≤halfNeumannC2ExtensionConstant*‖F‖ :=
  norm_halfNeumannC2CircleExtension_le F.val


end Steklov.Realization.Analytic
