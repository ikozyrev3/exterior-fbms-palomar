module

public import SteklovLean.Realization.Analytic.GluedSurface

@[expose] public section

/-! **The glued operator as an isomorphism, for given differences of the pieces.** -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets
local instance localInstance_dd10a703_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)
  (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)

/-- **The glued equations define an isomorphism**: the differences `D` are at most `ε`, the relation `𝒜_M x = y` is the graph of an isomorphism `𝒜` of the broken spaces, and the inverse has norm at most `2 b`. -/
def PieceDifferences.HasIsomorphism {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {hR : 0 < R} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
    {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (ε b : ℝ) : Prop :=
  D.Small ε ∧ ∃ 𝒜 : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, (∀ x y, D.IsGluedImage eF eH χ hα1 x y ↔ 𝒜 x = y) ∧ ∀ y, ‖𝒜.symm y‖ ≤ 2 * b * ‖y‖

variable {hF hH G hR δ c0 𝔯 h𝔯 χ hα1 eF eH}

theorem SurfaceCharts.HasGluedOperator.exists_isomorphism {ε b : ℝ} (h : G.HasGluedOperator hF hH hR δ c0 𝔯 h𝔯 χ hα1 eF eH ε b) :
    ∃ D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯, D.Reads hα1 G ∧ D.HasIsomorphism χ hα1 eF eH ε b := by
  obtain ⟨D, _, 𝒜, _, small, reads, _, glued, _, _, inv⟩ := h
  exact ⟨D, reads, small, 𝒜, glued, inv⟩


end Steklov.Realization.Analytic
