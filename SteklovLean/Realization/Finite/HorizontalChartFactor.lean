module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticleActualAnnulusChart

@[expose] public section

/-! The actual conformal factor in the joint inverse horizontal chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The chart multiplier pulled back by the physical inverse. -/
def articleHorizontalChartFactor
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  let q := g z
  sphereChartDenom (articleActualAnnulusChart z.1.1 z.1.2 0 q.1 q.2)


end SteklovLean.Realization.Finite


