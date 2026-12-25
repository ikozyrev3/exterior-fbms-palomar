module

public import SteklovLean.Realization.Analytic.RecentredCut

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, heights in recentred frames.** In the stacking the frame of a bridge is recentred, so the chart of the bridge and the chart of the tube differ by the transition `Λ_q`,
`|q| ≤ ν = O(τ |log τ|)`. `recentred_height`: a graph over the tangent plane of the recentred frame that is `κ`-close to a graph `b` of the base is, near a cut, the normal graph over the base of
a function bounded in `C³` by `C (κ + ν)`, up to the edge. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Par" => ℝ × ℝ

theorem recentre_pos {q : Par} {y : V} (hy : (q, y) ∈ recentreOpen) (h : 0 < y.1.re) : 0 < (recentre q y).1.re := by
  obtain ⟨hd, hs⟩ := hy
  change 0 < sphereChartDenom (chartVec y) at hd
  let X := chartVec y
  let Z := recentreFrame q (sphereChart X)
  change Z + sphereChartXAxis ≠ 0 at hs
  have X0 : X.ofLp 0 = y.1.re := (chartVec_coord y).1
  have nZ : ‖Z‖ ^ 2 - 1 = 2 * y.1.re / sphereChartDenom X := by
    rw [show ‖Z‖ = ‖sphereChart X‖ from (recentreFrame q).norm_map _, sphereChart_norm_sq_sub_one X hd.ne', X0]
  have e : (recentre q y).1.re = 2 / ‖Z + sphereChartXAxis‖ ^ 2 * (2 * y.1.re / sphereChartDenom X) := by
    rw [← nZ]; exact sphereChartInverse_axis_coord Z
  have := norm_pos_iff.mpr hs
  rw [e]; positivity


end Steklov.Realization.Analytic.Collar
