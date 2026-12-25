module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Analytic.NeckInvariance

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Nonlinear
end Steklov.Realization.Nonlinear
namespace SteklovLean.Realization.Assembly
end SteklovLean.Realization.Assembly

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The first jets of the corrected necks of the doublings are continuous in the force.** `doubling_neck_jet_limits`: the limits of `NeckJetLimit.lean` for the necks of all full and half bridges of the family of doublings with the forces `‖F‖ ≤ d²`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Assembly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_2c0d387f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A property that holds near `F₀` and near `q₀` in the set `T` holds at `F₀` and `q₀ ∈ T`. -/
theorem pure_le_prod_within {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {p : P × Q → Prop} {F₀ : P} {q₀ : Q} {T : Set Q} (h : ∀ᶠ y in 𝓝 F₀ ×ˢ 𝓝[T] q₀, p y) (hq : q₀ ∈ T) : p (F₀, q₀) := by
  obtain ⟨pa, ha, pb, hb, H⟩ := eventually_prod_iff.mp h
  exact H ha.self_of_nhds (hb.self_of_nhdsWithin hq)

/-- The inverse of the stretch maps the inner points of a neck to inner points. -/
theorem link_inverse_lt {S₀ S : ℝ} {k : ℝ → ℝ} (h2 : 2 < S₀) (L : NeckLink S₀ S (neckStretch S₀ S) k) {s : ℝ} (hs : |s| < S) : |k s| < S₀ := by
  have m := L.stretch_strictMono h2
  have hs := abs_lt.mp hs
  refine abs_lt.mpr ⟨m.lt_iff_lt.mp ?_, m.lt_iff_lt.mp ?_⟩
  · rw [neckStretch_left h2 S, L.right]; exact hs.1
  · rw [neckStretch_right h2 S, L.right]; exact hs.2


end Steklov.Realization.Analytic
