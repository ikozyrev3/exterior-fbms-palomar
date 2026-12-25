module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.ArticleStackingMiddleGraph

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the collars of the constructed stacking surface.** `stacking_surface_source` of the full development does not state that the base points of the middle graphs are small, which the results about
the cuts and the collars use. `stacking_surface_small` keeps this information, with the same proof; `stacking_surface_collars` states the cuts (`StackCuts`) and
the collars (`StackCollar`) for the half bridges of the constructed surface itself. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Steklov.Realization.Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.CompactComplementEnds

local notation "Plane" => ℝ × ℝ

/-- `stackMiddleGraph` with separated angles and base points smaller than `κ`. -/
def smallMiddleGraph {N : ℕ → ℕ} (κ d : ℝ) (W : Plane → Plane) (ell : ℕ) (r : ℝ) (a : (i : ℕ) → Fin (N i) → Real.Angle) (s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ)
    (b p : ℝ) (i : ℕ) (j : Fin (N i)) (B : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ψ : middlePoles N i → ℝ) (X : Plane → Plane),
    (middleLifts a i ell (show AddCircle (2*Real.pi) from a i j) ψ ∧ ∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) ∧
    (∀ y ∈ Metric.ball (0:Plane) r, ‖X y‖ < κ ∧ middleSurface W (((b,p),((α i + α (i+1))/2,(middleWeight s i ell,ψ))),X y) = (y,Function.uncurry B y)) ∧
    Function.uncurry B 0 = 0 ∧ fderiv ℝ (Function.uncurry B) 0 = 0 ∧
    ∀ t : ℝ, |t| < r → fderiv ℝ (Function.uncurry B) (0,t) (1,0) = 0


end Steklov.Realization.Analytic.Collar
