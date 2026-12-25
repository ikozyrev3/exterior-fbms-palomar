module

public import SteklovLean.Realization.Assembly.ProjectedGlobal

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **thm:actualinverse for any glued surface.** `linear_global`: `𝒜_M x = y` with a global source and zero jumps implies that `x` is a global height. `HasActualInverse`: the two-sided inverse `𝒬_M`, its bound and its action on global sources; it follows from
prop:operator (`HasGluedOperator`) and the control of the cuts. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_d9e5ae2b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


/-- **The cuts of a surface are placed**: every end of a neck is a full or a half cut with closeness `e₀` and radius at most `R₀`. This is `CutsControlled` without the lower bound of the charts, which the linear problem does not need. -/
structure CutsPlaced (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (e₀ R₀ : ℝ) : Prop where
  full : ∀ p : EF × Bool, 3 ≤ ‖G.pF p.1‖ ∧ ∃ (Z : ℂ → ExteriorAmbient) (c : ℝ) (hc : 0 < c) (hc1 : c < 1), G.ZF (eF p).1 (eF p).2 = cutChart R Z ∧
    IsFullCut (T (eF p).1) hc hc1 (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Z (eF p).2 (G.aF p.1) (SF p.1) (endSign p.2) R e₀ R₀
  half : ∀ p : EH × Bool, ∃ (Z : ℂ → ExteriorAmbient) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), G.ZH (eH p).1 (eH p).2 = cutChart R Z ∧
    Wide.IsHalfCut (T (eH p).1) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Z (eH p).2 θ L (G.aH p.1) (SH p.1) (endSign p.2) R e₀ R₀

theorem CutsControlled.placed {G : SurfaceCharts EF EH I T} {m e₀ R₀ : ℝ} (h : CutsControlled G SF SH R eF eH m e₀ R₀) : CutsPlaced G SF SH R eF eH e₀ R₀ :=
  ⟨fun p => ⟨(h.full p).1, (h.full p).2.1⟩, fun p => (h.half p).1⟩


end Steklov.Realization.Nonlinear
