module

public import SteklovLean.Realization.Analytic.SheetOperatorTransport

@[expose] public section

/-! **The sheet components of the glued operator.** If the differences of the pieces read a surface, then the source of the sheet `i` in `𝒜 x = y` is `𝔯² J_X u`, where `X` is the chart of the sheet and `u` the height on it. So the
sheet component of `𝒜` is an operator that reads the chart (`IsSheetOperator`) and depends only on the height on the same sheet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets
local instance localInstance_ffcb4209_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The source of the sheet `i` in the relation `𝒜 x = y`. -/
theorem PieceDifferences.IsGluedImage.sheet_equation {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} (hD : D.Reads hα1 G) {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (h : D.IsGluedImage eF eH χ hα1 x y) (i : I) {u : (SheetHeightData.mk (T i) R hR α δ).Space} (hu : x.2 i = u) (p : ℝ × ℝ) (h1 : filledDoublingA (T i).d < p.1) (h2 : (T i).outside R p) :
    (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) (sheetJetPoint (filledDoublingA (T i).d) p) =
      𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ^ 2 * chartJacobi (G.X i) ((SheetHeightData.mk (T i) R hR α δ).toFun u) p := by
  subst hu
  have a := (IsBrokenImage.sheet h i).equation p h1 h2
  have c := hD.sheet i (x.2 i) p h1 h2
  have e1 : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun ((y - D.fn eF eH x).2.1 i) = (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i) - (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (D.sheet i (x.2 i)) :=
    map_sub _ _ _
  have e2 : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun ((-D.sheet i) (x.2 i)) = -(sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (D.sheet i (x.2 i)) :=
    map_neg _ _
  rw [e1, Pi.sub_apply] at a
  rw [e2, Pi.neg_apply] at c
  change _ = 𝔯 i _ ^ 2 * _ at a
  change _ = 𝔯 i _ ^ 2 * (_ - _) at c
  linear_combination a - c

/-- The height that is `u` on the sheet `i` and zero on the other pieces. -/
def sheetInclusion [DecidableEq I] (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (T : I → ReferenceSheet) (hR : 0 < R) (α : ℝ≥0) (δ : ℝ) (i : I) :
    (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] BrokenHeights hF hH T hR α δ :=
  (ContinuousLinearMap.inr ℝ (NeckHeights hF hH α) (∀ i, (SheetHeightData.mk (T i) R hR α δ).Space)).comp (ContinuousLinearMap.single ℝ (fun i => (SheetHeightData.mk (T i) R hR α δ).Space) i)

/-- The component of the data on the sheet `i`. -/
def sheetProjection (T : I → ReferenceSheet) (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
    (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) (SF : EF → ℝ) (SH : EH → ℝ) (i : I) :
    BrokenData T hR α δ c0 𝔯 h𝔯 SF SH →L[ℝ] (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- **The sheet component of the glued operator reads the chart of the sheet.** -/
theorem PieceDifferences.exists_sheetOperator {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} (hD : D.Reads hα1 G) {𝒜 : BrokenHeights hF hH T hR α δ →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (h : ∀ x, D.IsGluedImage eF eH χ hα1 x (𝒜 x)) (i : I) {C Λ0 K r1 Kκ : ℝ} (adm : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 K r1 Kκ) :
    ∃ N : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Space →L[ℝ] (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsSheetOperator (G.X i) N ∧
      ∀ x : BrokenHeights hF hH T hR α δ, (𝒜 x).2.1 i = N (x.2 i) := by
  classical
  let N := (sheetProjection T hR α δ c0 𝔯 h𝔯 SF SH i).comp (𝒜.comp (sheetInclusion hF hH T hR α δ i))
  have e (u : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Space) : (sheetInclusion hF hH T hR α δ i u).2 i = u := Pi.single_eq_same (M := fun i => (SheetHeightData.mk (T i) R hR α δ).Space) i u
  have hN : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsSheetOperator (G.X i) N := fun u p h1 h2 => (h (sheetInclusion hF hH T hR α δ i u)).sheet_equation hD i (e u) p h1 h2
  exact ⟨N, hN, fun x => SheetOperatorData.source_ext adm fun p h1 h2 => ((h x).sheet_equation hD i rfl p h1 h2).trans (hN (x.2 i) p h1 h2).symm⟩


end Steklov.Realization.Analytic
