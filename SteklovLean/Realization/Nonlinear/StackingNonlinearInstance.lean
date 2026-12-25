module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.StackingNeckMaps
public import SteklovLean.Realization.Analytic.StackingSurface
public import SteklovLean.Realization.Nonlinear.StackingCollar

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear, the estimate for the constructed stacking, without hypotheses on the surface.** The proof follows `stacking_operator` of the full development. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Nonlinear
open Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_98616888_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **Small middle graphs give the edge condition and the collars**: the base points of the middle graphs have only to be smaller than a number `κ` that depends on `W` and `d`. -/
theorem small_middle_bridges_quadratic {rad : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow rad U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) rad)) (hrad : 0 < rad)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (n : ℕ → ℕ) (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (W : ℝ × ℝ → ℝ × ℝ) (d : ℝ) :
    ∃ κ ρ₁ K₁ : ℝ, 0 < κ ∧ 0 < ρ₁ ∧ 0 ≤ K₁ ∧ ((∃ δ, marksInverse W δ) → 0 < d → ∀ A r₀ : ℝ, 0 < r₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m),
      0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m w z.2.1 d → stackingPhysicalNormalizedEndData n m w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m w z) |Real.log τ|
      let a := stackingPhysicalAngle n m w z
      let s := stackingPhysicalWaist n m w q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s α
      ∀ i, 0 < i ∧ i < m + 2 → ∀ (j) (B : ℝ → ℝ → ℝ), smallMiddleGraph κ d W (m + 2) r₀ a s α (stackMiddle a u i j) (stackMiddleSlope a u i j) i j B →
        let v := stackGap W (m + 2) a s α i j
        halfInnerData A r₀ τ (s i j) (stackGapSlope (m + 2) a s α i j) β B v →
          (∀ sign y : ℝ, Real.sqrt τ < |y| → |y| < 4 * Real.sqrt τ → edgeNeumann (fun x => uncurry B x + sign * gapPlane v x) y) ∧ ∀ sign : ℝ, |sign| = 1 →
          StackCollarQuadratic flow ρ₁ K₁ (1 / 20) C τ (a i j) (stackMiddle a u i j, stackMiddleSlope a u i j) (u (stackSide i sign)) (stackBase a (m + 2) (Real.sqrt τ) (stackSide i sign)) B v sign) := by
  by_cases h : (∃ δ, marksInverse W δ) ∧ 0 < d
  · obtain ⟨⟨δ, hW⟩, hd⟩ := h
    let b : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
    have hs : ∀ r, b r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2 := fun r hr => by
      have h : r ∈ ball (1 : ℝ) (1 / 4) := by
        have := mem_support.mpr hr
        rwa [b.support_eq] at this
      rw [mem_ball, Real.dist_eq, abs_lt] at h
      constructor <;> linarith [h.1, h.2]
    have h1 : b 1 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    obtain ⟨κ₁, hκ₁, neu⟩ := stacking_plateau_neumann hW n m hd hβ hβ1
    obtain ⟨κ₂, ρ₁, K₁, hκ₂, hρ₁, hK₁, collars⟩ := stacking_collar_operator_four fl hflow hrad hU b.contDiff hs h1 hW n m hd hβ hβ1 (show (0 : ℝ) < 1 / 20 by norm_num)
    refine ⟨min κ₁ κ₂, ρ₁, K₁, lt_min hκ₁ hκ₂, hρ₁, hK₁, fun _ _ A r₀ hr₀ => ?_⟩
    obtain ⟨C₂, hC₂, collars⟩ := collars A r₀ hr₀
    refine ⟨C₂, hC₂, ?_⟩
    filter_upwards [neu A r₀ hr₀, collars] with τ neu collars
    intro w q z hq hq1 hz sep data α a s u i hi j B mid v inner
    obtain ⟨ψ, X, li, gr, -⟩ := mid
    exact ⟨neu w q z hq hq1 hz sep data i hi j ψ X B li.2 (fun y hy => ⟨(gr y hy).1.trans_le (min_le_left _ _), (gr y hy).2⟩) inner,
      collars w q z hq hq1 hz sep data i hi j ψ X B li.2 (fun y hy => ⟨(gr y hy).1.trans_le (min_le_right _ _), (gr y hy).2⟩) inner⟩
  · exact ⟨1, 1, 0, one_pos, one_pos, le_rfl, fun a b => absurd ⟨a, b⟩ h⟩


end Steklov.Realization.Nonlinear
