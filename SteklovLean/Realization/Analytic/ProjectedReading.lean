module

public import SteklovLean.Realization.Nonlinear.CurvatureMap

@[expose] public section

/-! **The projected equation as broken data.** For a height `x = (u, z)` the data `H_F(u) - Ψ z` with the gauges of `u`; the residual of the approximate solution `x` is this quantity. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Nonlinear
open Set Filter Metric Function
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_a4291610_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1}

/-- **`r` is `H_F(u) - Ψ z` for `x = (u, z)`**, piece by piece on the open pieces, with the gauges of `u`. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.ReadsEquation (G : SurfaceCharts EF EH I T) (flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient)
    (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1) (x : BrokenHeights hF hH T hR α δ) (r : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) : Prop where
  neckF : ∀ e, ∀ p : Icc (-SF e) (SF e), |p.1| < SF e → ∀ φ : ℝ, values (r.1.1 e) (p, (φ : AddCircle (2 * Real.pi))) =
    chartCurvature flow (fun q => G.pF e + G.qF e (G.YF e q)) (G.aF e * Real.cosh p.1) (heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0) (p.1, φ) - values (articleBrokenFullCoreProfileCLM χ α hα1 (x.1.2.1 e)) (p, (φ : AddCircle (2 * Real.pi)))
  neckH : ∀ e, ∀ p : HalfAngularCylinder (SH e), |p.1.1| < SH e → |p.2.1| < Real.pi / 2 → values (r.1.2.2.1 e) p =
    chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0) (p.1.1, p.2.1) - values (articleBrokenHalfCoreProfileCLM χ α hα1 (x.1.2.2.2 e)) p
  sheet : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (r.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) =
    𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartCurvature flow (G.X i) 1 ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)) p
  gaugeF : r.1.2.1 = fun e => fullGaugeCLM (neckDN_pos (hF e)) (x.1.1 e)
  gaugeH : r.1.2.2.2 = fun e => halfGaugeCLM (neckDN_pos (hH e)) (x.1.2.2.1 e)


end Steklov.Realization.Nonlinear
