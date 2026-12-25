module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.CollarChart
public import SteklovLean.Realization.Analytic.RecentredCut
public import SteklovLean.Realization.Finite.StackGraphChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The collars of the stackings in explicit form

`stacking_collar_operator` of the full development gives the collar map `Φ` and the height `H` of a cut of the stacking without a formula. Here the same
construction is stated with the formula `Φ y = y + χ(|y|/R) (Φ (R y/|y|) - R y/|y|)` and with the bound of the height, as for the doublings
(`half_collar_operator_family_explicit`). These determine the chart of the collar from the surface, which gives its continuity in the force.
The proof is that of `stacking_collar_operator`; only the first clause is new. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
open Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The body of `StackCollar`, with the collar map `Φ`, the graph `f`, the displacement `ξ` and the height `H` as arguments. -/
def StackCollarData (σ C τ : ℝ) (θ : Real.Angle) (p : Pl) (u : stackCylinder → ℝ) (S₀ : Set stackCylinder) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (sign : ℝ)
    (Φ : ℂ → ℂ) (f : Pl → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ) : Prop :=
  let c : ℝ := 4 / 5
  let R := 5 / 2 * Real.sqrt τ
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (markPoint c θ.toReal y), s)
  let X := fun (f : Pl → ℝ) (x : ℂ) => stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))
  (∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re, x.im) = f (x.re, x.im)) ∧
  (∀ (outer : ℝ → Pl → ℝ) (g₀ : Pl → stackCylinder), stackSheetGraph θ p.1 p.2 (Real.sqrt τ) u S₀ g₀ (outer sign) →
    ∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
      interpolant χ a k c' (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im) = f (x.re, x.im)) ∧
  (∀ x ∈ side true, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - x‖ ≤ R / 10 ∧ X f x = S y (u (StackOuter.cylinderPoint T₀ (markPoint c θ.toReal y)))) ∧
  (∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → y + ξ y ∈ side true ∧ ‖ξ y‖ ≤ C * (τ * |Real.log τ|) ∧ X f (y + ξ y) = S y (H y)) ∧
  (∀ y ∈ side true, 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → H y = u (StackOuter.cylinderPoint T₀ (markPoint c θ.toReal y))) ∧
  BijOn Φ (side true) (side true) ∧ BijOn Φ {y | y.re = 0} {y | y.re = 0} ∧ (∀ y, ¬ (2 / 3 * R ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 2 * R) → Φ y = y) ∧
  (∀ y ∈ side true, ‖Φ y - y‖ ≤ C * (τ * |Real.log τ|)) ∧
  (∀ x ∈ side true, ‖x‖ = R → X f x = S (Φ x) (H (Φ x))) ∧
  (∀ y : ℂ, y.re = 0 → (fderivWithin ℝ Φ (side true) y 1).im = 0) ∧
  (∀ y : ℂ, y.re = 0 → 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ∃ E : ℂ →L[ℝ] ℝ, HasFDerivWithinAt H E (side true) y ∧ E 1 = H y) ∧
  (∀ y : ℂ, y.re = 0 → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → ‖S (Φ y) (H (Φ y))‖ = 1 ∧ ∃ (D : ℂ →L[ℝ] ExteriorAmbient) (m : ℝ), 0 < m ∧
    HasFDerivWithinAt (fun y => S (Φ y) (H (Φ y))) D (side true) y ∧ D 1 = m • S (Φ y) (H (Φ y))) ∧
  ∀ (α s : ℝ) (z₀ : ℂ) (D : Set Pl), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → 0 ≤ z₀.re → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
    (∀ v ∈ D, 0 < (z₀ + s • Jets.planeC v).re) →
    (∀ v ∈ ball (0 : Pl) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
    CollarComparison α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) (C * (Real.sqrt τ * |Real.log τ|)) D (fun v => (normalPhase c (markPoint c θ.toReal (z₀ + s • Jets.planeC v))).1)
      fun v => S (Φ (z₀ + s • Jets.planeC v)) (H (Φ (z₀ + s • Jets.planeC v)))

/-- The explicit form: `H₁` is the parameter on the normal geodesic `halfPhase`, and `Φ` is determined by its values on the cut `|y| = R`. In the
coordinates of the tube of the mark, recentred by `p`, the graph of `f` is the graph of `H₁`; the point of the graph over the normal at `y` is unique. -/
def StackCollarForm (χ : ℝ → ℝ) (C τ : ℝ) (θ : Real.Angle) (p : Pl) (f : Pl → ℝ) (ξ : ℂ → ℂ) (Φ : ℂ → ℂ) (H : ℂ → ℝ) : Prop :=
  let c : ℝ := 4 / 5
  let R := 5 / 2 * Real.sqrt τ
  ∃ H₁ : ℂ → ℝ, (∀ y ∈ side true, endpoint (normalPhase c (markPoint c θ.toReal y), H y) = endpoint (halfPhase c θ.toReal y, H₁ y)) ∧
    (∀ y : ℂ, y ≠ 0 → Φ y = y + χ (‖y‖ / R) • (Φ (R • dir y) - R • dir y)) ∧
    (∀ y ∈ side true, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → |H₁ y| ≤ C * (τ * |Real.log τ|) ∧ (p, ((y + ξ y, pull f (y + ξ y)) : V)) ∈ recentreOpen ∧
      halfTube c θ.toReal (y, H₁ y) = recentre p (y + ξ y, pull f (y + ξ y)) ∧ ContDiffWithinAt ℝ 3 H₁ (side true) y ∧
      ∀ x ∈ side true, ‖x - y‖ ≤ R / 10 → ∀ h : ℝ, |h| ≤ 7 * Real.sqrt τ → halfTube c θ.toReal (y, h) = recentre p (x, pull f x) → x = y + ξ y ∧ h = H₁ y) ∧
    ∀ x ∈ side true, ‖x‖ = R → (p, ((x, pull f x) : V)) ∈ recentreOpen ∧ halfTube c θ.toReal (Φ x, H₁ (Φ x)) = recentre p (x, pull f x)


end SteklovLean.Realization.Assembly
