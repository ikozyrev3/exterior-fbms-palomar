module

public import SteklovLean.Realization.Analytic.GluedInverse
public import SteklovLean.Realization.Analytic.SurfaceDifferences

@[expose] public section

/-! **The conclusion of prop:operator for a surface with given charts.** `HasGluedOperator G … ε b`: on the broken spaces the normalized operator of the surface with the charts `G` is `𝒜 = 𝒜₀ + L`,
`‖L‖ ≤ 2 ε`, and `𝒜` is an isomorphism with `‖𝒜⁻¹‖ ≤ 2 b`. It follows from the estimates of the pieces and from the bound `‖𝒜₀⁻¹‖ ≤ b` if `4 b ε ≤ 1`. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets
local instance localInstance_01e54e44_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)
  (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)

/-- **The normalized operator of the surface is an isomorphism close to `𝒜₀`.** `D` are the differences of the pieces: on each piece `𝒜₀` plus the difference is the normalized Jacobi operator or
the normalized conormal derivative of the chart of the surface. -/
def SurfaceCharts.HasGluedOperator (ε b : ℝ) : Prop :=
  ∃ (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (𝒜₀ 𝒜 : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH)
    (L : BrokenHeights hF hH T hR α δ →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH), D.Small ε ∧ D.Reads hα1 G ∧
    (∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ↔ 𝒜₀ x = y) ∧ (∀ x y, D.IsGluedImage eF eH χ hα1 x y ↔ 𝒜 x = y) ∧
    (∀ x, 𝒜 x = 𝒜₀ x + L x) ∧ ‖L‖ ≤ 2 * ε ∧ ∀ y, ‖𝒜.symm y‖ ≤ 2 * b * ‖y‖

variable {hF hH G hR δ c0 𝔯 h𝔯 χ hα1 eF eH}

/-- **prop:operator from the estimates of the pieces.** -/
theorem SurfaceCharts.hasGluedOperator {ε b : ℝ} (hε : 0 ≤ ε) (hb : 0 ≤ b) (hs : 4 * b * ε ≤ 1)
    (nF : ∀ e, FullNeckMaps (neckDN_pos (hF e)) α hα1 (G.aF e) (G.YF e) (G.pF e) (G.qF e) ε)
    (nH : ∀ e, HalfNeckMaps (neckDN_pos (hH e)) α hα1 (G.aH e) (G.YH e) (G.qH e) ε)
    (sh : ∀ i, ∃ L : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Space →L[ℝ] (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space,
      ‖L‖ ≤ ε ∧ (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsPerturbation (G.X i) L)
    (cF : ∀ i j, ∃ L : (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] CircleC1Jet α,
      IsFullFlatDifference (SheetHeightData.mk (T i) R hR α δ) ((T i).tF j).val ((T i).θF j) (filledDoublingScale (T i).d ((T i).tF j).val) R (G.ZF i j) L ∧ ‖L‖ ≤ ε)
    (cH : ∀ i j, ∃ L : (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] HalfNeumannC1Jet α,
      IsHalfFlatDifference (SheetHeightData.mk (T i) R hR α δ) (filledDoublingC (T i).d) R ((T i).θH j) (G.ZH i j) L ∧ ‖L‖ ≤ ε)
    (ref : ∃ e : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, (∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ↔ e x = y) ∧ ∀ y, ‖e.symm y‖ ≤ b * ‖y‖) :
    G.HasGluedOperator hF hH hR δ c0 𝔯 h𝔯 χ hα1 eF eH ε b :=
  (G.exists_differences hα1 nF nH sh cF cH).elim fun D hD => ref.elim fun e he => (D.exists_glued_equiv eF eH hε hD.1 hb hs e he.1 he.2).elim fun 𝒜 h => h.elim fun L hL =>
    ⟨D, e, 𝒜, L, hD.1, hD.2, he.1, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2⟩


end Steklov.Realization.Analytic
