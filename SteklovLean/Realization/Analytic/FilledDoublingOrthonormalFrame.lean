module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledDoublingAnnulusMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionInducedMetric
end SteklovLean.ImmersionInducedMetric

@[expose] public section

/-! An actual orthonormal frame for the induced annulus metric.
The ambient vectors are images of parameter vectors under the native
immersion differential, rather than an assumed orthonormal basis. -/
noncomputable section
open Manifold
open scoped NNReal RealInnerProductSpace
namespace Steklov.Realization.Analytic
open Holder Neck SteklovLean.ImmersionInducedMetric


theorem filledDoublingScale_pos_all {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    0<filledDoublingScale d t := by
  change 0<filledDoublingWaist d*Real.cosh t
  exact mul_pos (filledDoublingWaist_pos hd0 hd) (Real.cosh_pos t)


end Steklov.Realization.Analytic
