module

public import SteklovLean.Realization.Analytic.FullCentre
public import SteklovLean.Realization.Analytic.HalfBase

@[expose] public section

/-! **The collar charts are determined by the surface.** `CanonicalCollar` lists the facts which determine a chart `Z y = E(Φ y, H(Φ y))` of the collar of the cut at a half centre: `E` is the normal tube of the catenoid,
the surface is a vertical graph `f` prescribed by the construction, `H` is the only small normal height of the surface near `y`, the tube is injective and `Φ` is radial with the profile `χ`. -/
noncomputable section
open Set Metric Filter Topology Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.StackOuter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ

/-- The vertical graph of `f` in the frame of a half centre. -/
def centreGraph (c : ℝ) (φ : Real.Angle) (f : Pl → ℝ) (x : ℂ) : E3 := halfFrame c φ (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))

/-- The normal tube of the catenoid at a half centre. -/
def centreTube (c : ℝ) (φ : Real.Angle) (y : ℂ) (s : ℝ) : E3 := endpoint (halfPhase c (Real.Angle.toReal φ) y, s)

structure CanonicalCollar {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (sign : ℝ)
    (χ : ℝ → ℝ) (Z : ℂ → E3) (Φ ξ : ℂ → ℂ) (f : Pl → ℝ) (H : ℂ → ℝ) : Prop where
  plateau : ∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) (x.re, x.im) = f (x.re, x.im)
  inter : ∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ), interpolant χ a k c' (Real.sqrt τ) B (gapPlane gap) (h.outerData i) sign (x.re, x.im) = f (x.re, x.im)
  place : ∀ y ∈ side true, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → y + ξ y ∈ side true ∧ ‖ξ y‖ ≤ 5 / 2 * Real.sqrt τ / 10 ∧ |H y| ≤ 7 * Real.sqrt τ ∧
    centreGraph (realizationCriticalParameter d) (A.boundaryAngle i) f (y + ξ y) = centreTube (realizationCriticalParameter d) (A.boundaryAngle i) y (H y)
  unique : ∀ y ∈ side true, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → ∀ x ∈ side true, ‖x - y‖ ≤ 5 / 2 * Real.sqrt τ / 10 → ∀ s : ℝ, |s| ≤ 7 * Real.sqrt τ →
    centreGraph (realizationCriticalParameter d) (A.boundaryAngle i) f x = centreTube (realizationCriticalParameter d) (A.boundaryAngle i) y s → s = H y
  sheet : ∀ y ∈ side true, 13 / 20 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * Real.sqrt τ) → 4 * Real.sqrt τ ≤ ‖y + ξ y‖ →
    H y = doublingSheets τ d A (sideSheet sign) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) (markPoint (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle i)) y)) /
      halfLength (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle i)) y
  inj : ∀ y ∈ side true, ∀ y' ∈ side true, ‖y‖ < 2 * (5 / 2 * Real.sqrt τ) → ‖y'‖ < 2 * (5 / 2 * Real.sqrt τ) → ∀ s s' : ℝ, |s| ≤ 7 * Real.sqrt τ → |s'| ≤ 7 * Real.sqrt τ →
    centreTube (realizationCriticalParameter d) (A.boundaryAngle i) y s = centreTube (realizationCriticalParameter d) (A.boundaryAngle i) y' s' → y = y'
  maps : MapsTo Φ (side true) (side true)
  near : ∀ y ∈ side true, ‖Φ y - y‖ ≤ 5 / 2 * Real.sqrt τ / 10
  radial : ∀ y : ℂ, y ≠ 0 → Φ y = y + χ (‖y‖ / (5 / 2 * Real.sqrt τ)) • (Φ ((5 / 2 * Real.sqrt τ) • dir y) - (5 / 2 * Real.sqrt τ) • dir y)
  cut : ∀ x ∈ side true, ‖x‖ = 5 / 2 * Real.sqrt τ → centreGraph (realizationCriticalParameter d) (A.boundaryAngle i) f x = centreTube (realizationCriticalParameter d) (A.boundaryAngle i) (Φ x) (H (Φ x))
  chart : ∀ y ∈ side true, Z y = centreTube (realizationCriticalParameter d) (A.boundaryAngle i) (Φ y) (H (Φ y))

/-- The radial profile of the collar maps, the same at all cuts. -/
def collarProfile : ℝ → ℝ := (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ))

/-- `Z` is the chart of the collar determined by the surface. -/
def IsCanonicalCollar {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (i : W) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (sign : ℝ) (Z : ℂ → E3) : Prop :=
  ∃ Φ ξ f H, CanonicalCollar h i B gap sign collarProfile Z Φ ξ f H
end Steklov.Realization.Nonlinear
