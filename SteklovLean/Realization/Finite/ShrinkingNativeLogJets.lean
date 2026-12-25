module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.UniformGeometryArticlePoleJets

@[expose] public section

/-! Native normalized Green-error jets on shrinking pole annuli. -/
noncomputable section
open Set Filter
open scoped Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite


/-- The actual nonreflected error at two independently lifted native
angles, in coordinates translated by the common critical height. -/
def nativeCriticalNonreflectedError (d : ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  interiorNonreflectedError (realizationCriticalParameter d)
    (realizationCriticalHeight d + q.1.1) (realizationCriticalHeight d + q.1.2)
    (q.2.1 - q.2.2)


end SteklovLean.Realization.Finite


