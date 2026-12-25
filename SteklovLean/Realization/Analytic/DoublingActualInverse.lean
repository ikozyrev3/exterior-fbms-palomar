module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Analytic.GluedIsomorphism

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Nonlinear
end Steklov.Realization.Nonlinear
namespace SteklovLean.Realization.Assembly
end SteklovLean.Realization.Assembly

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, lem:continuity and thm:actualinverse on one family of doublings with `γ, b ≥ 1`.** `doubling_actual_inverse_family`: for all small `d` there is one family of surfaces for the forces `‖F‖ ≤ d²` such that `‖𝒜_M - 𝒜₀‖ ≤ 2 E √τ |log τ|^p` on the same broken spaces,
`𝒜_M` has a two-sided inverse with the bound `2 k |log τ|^k`, the operator and its inverse are continuous in `F` in the operator norm after the explicit changes of variables, and a global source with zero jumps gives one global height on the surface. -/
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_849e2603_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Two operators given by relations that differ by a small linear map. -/
theorem exists_near_operators {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r₀ r : X → Y → Prop} {f : X → Y} {ε : ℝ} (hr : ∀ x y, r x y ↔ r₀ x (y - f x)) (𝒜 : X ≃L[ℝ] Y) (im : ∀ x y, r x y ↔ 𝒜 x = y) (L : X →L[ℝ] Y) (hL : ∀ x, L x = f x) (nL : ‖L‖ ≤ ε) :
    ∃ 𝒜₀ 𝒜 : X →L[ℝ] Y, (∀ x y, r₀ x y ↔ 𝒜₀ x = y) ∧ (∀ x y, r x y ↔ 𝒜 x = y) ∧ ‖𝒜 - 𝒜₀‖ ≤ ε := by
  refine ⟨(𝒜 : X →L[ℝ] Y) - L, 𝒜, fun x y => ?_, im, by rwa [sub_sub_cancel]⟩
  have a : r x (y + f x) ↔ r₀ x y := by rw [hr, add_sub_cancel_right]
  rw [← a, im, ← hL]
  exact sub_eq_iff_eq_add.symm

section reference
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ}
  {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}

/-- `𝒜_M` and the reference operator `𝒜₀` are bounded operators on the same broken spaces, and `‖𝒜_M - 𝒜₀‖ ≤ ε`. -/
def PieceDifferences.IsNear (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (ε : ℝ) : Prop :=
  ∃ 𝒜₀ 𝒜 : BrokenHeights hF hH T hR α δ →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, (∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ↔ 𝒜₀ x = y) ∧ (∀ x y, D.IsGluedImage eF eH χ hα1 x y ↔ 𝒜 x = y) ∧ ‖𝒜 - 𝒜₀‖ ≤ ε

theorem PieceDifferences.HasIsomorphism.isNear {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {ε s : ℝ} (hε : 0 ≤ ε) (h : D.HasIsomorphism χ hα1 eF eH ε s) : D.IsNear χ hα1 eF eH (2 * ε) := by
  exact h.2.elim fun 𝒜 h𝒜 => (D.exists_map eF eH hε h.1).elim fun L hL => exists_near_operators (r := D.IsGluedImage eF eH χ hα1) (fun _ _ => Iff.rfl) 𝒜 h𝒜.1 L hL.1 hL.2

end reference


end Steklov.Realization.Analytic
