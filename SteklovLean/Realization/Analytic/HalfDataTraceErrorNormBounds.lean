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

/-! Original half-data norm and uniform positive coupled smallness for
compatible C2/C1 half trace errors. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter
local instance localInstance_af76e6a0_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


theorem halfData_value_error_eq_of_circle_error {α : ℝ≥0} (F : HalfMeanZeroC2Jet α)
    (x : NeckHalfAngle) {v e : ℝ}
    (he : v-(halfNeumannC2EvenExtension F.val).val.val.1 (x.val : AddCircle (2*Real.pi))=e) :
    v-F.val.val.val.1 x=e := by
  have hv : (halfNeumannC2EvenExtension F.val).val.val.1 (x.val : AddCircle (2*Real.pi))=
      F.val.val.val.1 x := halfNeumannHeightCircleMap_on_interval F.val x
  exact (congrArg (fun z : ℝ => v-z) hv.symm).trans he


end Steklov.Realization.Analytic
