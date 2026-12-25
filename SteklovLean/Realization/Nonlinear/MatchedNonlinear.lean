module

public import SteklovLean.Realization.Nonlinear.BrokenRemainder
public import SteklovLean.Realization.Nonlinear.NeckNonlinear

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear for the doubling with `γ, b ≥ 1`, the estimate.** In the same charts the surface has the glued operator and a remainder map on the ball of radius `ρ τ` with constant `D / τ`; `ρ`, `D` do not depend on `d`
and `F`. The proofs follow `matched_glued_operator` and `matched_operator`; the charts of the collars satisfy both estimates. -/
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
local instance localInstance_3f1b1323_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
open SteklovLean.Realization.Finite.FreeBoundary
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The radius and the constant of a neck of waist `a ≥ w τ` in terms of `τ`. -/
theorem neck_budget {ρN CN w a τ ρ D : ℝ} (ht : 0 < τ) (hw : 0 < w) (ha : τ * w ≤ a) (hρN : 0 ≤ ρN) (hCN : 0 ≤ CN) (h1 : ρ ≤ ρN * w) (h2 : 73728 * CN / w ≤ D) : ρ * τ ≤ ρN * a ∧ 73728 * CN / a ≤ D / τ := by
  constructor
  · calc ρ * τ ≤ ρN * w * τ := mul_le_mul_of_nonneg_right h1 ht.le
      _ = ρN * (τ * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hρN
  · calc 73728 * CN / a ≤ 73728 * CN / (τ * w) := div_le_div_of_nonneg_left (by positivity) (by positivity) ha
      _ = 73728 * CN / w / τ := by rw [div_div, mul_comm τ]
      _ ≤ D / τ := div_le_div_of_nonneg_right h2 ht.le

theorem ChartPieceQuadratic.weaken {flow : Phase × ℝ → Phase} {ρ₀ ρ₁ K K' σ a c t l R : ℝ} {Z : ℂ → ExteriorAmbient} (h : ChartPieceQuadratic flow ρ₀ K σ a c t l R Z) (hρ : ρ₁ ≤ ρ₀) (hK : K ≤ K') (hc : 0 < c) (hc1 : c < 1) (hl : 0 < l) (hσ : 0 < σ) (hR : 0 < R) :
    ChartPieceQuadratic flow ρ₁ K' σ a c t l R Z := by
  intro α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact (h α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mono (mul_pos (annulusRadius_pos hc hc1 _) (div_pos (lt_of_lt_of_le (by positivity) h3) hl)) hρ hK

/-- `half_neck_remainder_map` on a smaller ball. -/
theorem half_neck_remainder_tau {flow : Phase × ℝ → Phase} {S a ρ C r K : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) {Y : ℝ × ℝ → ExteriorAmbient} (h : PatchwiseQuadratic true flow S a α ρ C Y)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hS : 0 < S) (rr : r ≤ ρ * a) (kk : 73728 * C / a ≤ K) :
    ∃ f : ArticleBrokenHalfNeckHeight hS.le α → ArticleBrokenHalfNeckSource S α, f 0 = 0 ∧
      (∀ U, ‖U‖ ≤ r → ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values (f U) p = neckRemainder flow a Y hS.le U.val (p.1.1, p.2.1)) ∧ QuadraticMap r K f := by
  obtain ⟨f, f0, f1, f2⟩ := half_neck_remainder_map hα hα1 h ha hρ hC hS
  exact ⟨f, f0, fun W hW => f1 W (hW.trans rr), QuadraticMap.weaken f2 rr kk⟩


end Steklov.Realization.Nonlinear
