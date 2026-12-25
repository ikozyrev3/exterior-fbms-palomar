module

public import SteklovLean.Realization.Analytic.RecentredCut
public import SteklovLean.Realization.Finite.StackGraphChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the collars of the cuts of the stacking.** `stacking_collar_operator`: near every mark and on both sides the surface of the stacking is the normal graph of a height `H` over the
critical catenoid, the collar map `Φ` of `stacking_cuts` carries the round cut to the actual cut of this graph, and in the coordinate of the collar map the operator and the normalized conormals differ from
those of the catenoid by `C √τ |log τ|` on patches of size `s ≥ σ R`, which may touch the edge. `stacking_bridges_collars`: the half bridges of the construction have these collars. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Pl" => ℝ × ℝ

theorem graph_vec (f : Pl → ℝ) (x : ℂ) : articlePregluingVerticalGraphPoint f (x.re, x.im) = chartVec (x, pull f x) := split_point (chartSplit_vec _) rfl

/-- A point of a graph in the recentred frame on the auxiliary normal through a point of the catenoid. -/
theorem recentred_graph_space {θ : Real.Angle} {p : Pl} {f : Pl → ℝ} {x y : ℂ} {s : ℝ} (mem : (p, ((x, pull f x) : V)) ∈ recentreOpen)
    (h : halfTube (4 / 5) θ.toReal (y, s) = recentre p (x, pull f x)) (ne : halfTube (4 / 5) θ.toReal (y, s) ≠ 0) :
    stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) = endpoint (halfPhase (4 / 5) θ.toReal y, s) := by
  rw [stackFrame_recentre, graph_vec]
  exact recentred_space mem (by rw [← h]; exact ne) h

/-- The converse: a point of a graph on an auxiliary normal, in the coordinates of the tube. -/
theorem recentred_tube {θ : Real.Angle} {p : Pl} {f : Pl → ℝ} {x y : ℂ} {s : ℝ}
    (h : stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) = endpoint (halfPhase (4 / 5) θ.toReal y, s)) :
    halfTube (4 / 5) θ.toReal (y, s) = recentre p (x, pull f x) := by
  change chartSplit (sphereChartInverse ((halfFrame (4 / 5) θ).symm (endpoint (halfPhase (4 / 5) θ.toReal y, s)))) = _
  rw [← h, stackFrame_recentre, graph_vec, LinearIsometryEquiv.symm_apply_apply]
  rfl


end Steklov.Realization.Analytic.Collar
