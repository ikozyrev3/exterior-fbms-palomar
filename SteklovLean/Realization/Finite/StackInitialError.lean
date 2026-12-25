module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.StackSeamPoints

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The initial error of the constructed stacking

The surface of `stacking_surface_source` satisfies the bound of the initial error in the norm of the source space,
uniformly on the force ball. The mean curvature in this statement exists at every point.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

theorem bridgeError_mono {χ : ℝ → ℝ} {a k c α τ S ε D D' : ℝ} {B : Plane → ℝ} (ha : 0 < a) (hε : 0 < ε)
    (h : bridgeError true χ a k 0 c α τ S ε D B) (hD : D ≤ D') : bridgeError true χ a k 0 c α τ S ε D' B := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨fun x hx hx' => ?_,fun s hs => ?_,h₃⟩
  · obtain ⟨g₁,g₂,g₃⟩ := h₁ x hx hx'
    exact ⟨g₁,fun y hy => ⟨(g₂ y hy).1,(g₂ y hy).2.trans hD⟩,fun y hy z hz => (g₃ y hy z hz).trans
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg dist_nonneg _))⟩
  · obtain ⟨f,g₁,g₂⟩ := h₂ s hs
    refine ⟨f,g₁,fun R hR hR' => ⟨(g₂ R hR hR').1,ringBound_mono (g₂ R hR hR').2 ?_ hD⟩⟩
    exact lt_of_lt_of_le (by positivity) hR


end SteklovLean.Realization.Finite.StackOuter
