module

public import SteklovLean.Realization.Analytic.DoublingSurfaceFamily
public import SteklovLean.Realization.Analytic.SheetCutTransport
public import SteklovLean.Realization.Analytic.SheetOperatorTransport
public import SteklovLean.Realization.Analytic.SheetTransport

@[expose] public section

/-! **The sheets of a family of doublings, transported to the sheets of the force `0`.** One choice of isomorphisms of the spaces of the sheets, for which the operators on the sheets and the conormals at all holes are continuous. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_9a3a94e7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- **The sheets**: isomorphisms `eU`, `eQ`, the compositions with `doublingMove`, with polynomial bounds, for which the transported operators `N` and the differences of the conormals at the full and half holes are continuous in the force. -/
theorem doubling_surface_sheets (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (N0 k : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (Kf Kh r₃ : ℝ) {CZ CH : ℝ} (hCZ : 0 < CZ) (hCH : 0 ≤ CH) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
      (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1.le δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k),
      ∃ (eU : ∀ F r, ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).Space ≃L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).Space) (eQ : ∀ F r, ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks F r) c0 (𝓕.𝔯 F r) (𝓕.h𝔯 F r)).Space ≃L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks (zeroForce γ b d) r) c0 (𝓕.𝔯 (zeroForce γ b d) r) (𝓕.h𝔯 (zeroForce γ b d) r)).Space),
        ((∀ F r u, ∀ p ∈ ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).closed, ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).toFun (eU F r u) p = ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).toFun u (doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1 p)) ∧
          (∀ F r q, ∀ p ∈ sheetClosedDomain (sheetTau (𝓕.marks (zeroForce γ b d) r).tF) (mixAngle (𝓕.marks (zeroForce γ b d) r).θF (𝓕.marks (zeroForce γ b d) r).θH) (sheetHole (doublingSheetBase γ b hd hd1 α δ).R (𝓕.marks (zeroForce γ b d) r).tF), ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks (zeroForce γ b d) r) c0 (𝓕.𝔯 (zeroForce γ b d) r) (𝓕.h𝔯 (zeroForce γ b d) r)).toFun (eQ F r q) p = ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks F r) c0 (𝓕.𝔯 F r) (𝓕.h𝔯 F r)).toFun q (cylinderMap (filledDoublingA d) (doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) p)) ∧
          (∀ F r, ‖(eU F r : ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).Space)‖ ≤ A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N) ∧ (∀ F r, ‖((eU F r).symm : ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).Space)‖ ≤ A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N) ∧
          (∀ F r, ‖(eQ F r : ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks F r) c0 (𝓕.𝔯 F r) (𝓕.h𝔯 F r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks (zeroForce γ b d) r) c0 (𝓕.𝔯 (zeroForce γ b d) r) (𝓕.h𝔯 (zeroForce γ b d) r)).Space)‖ ≤ A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N) ∧ ∀ F r, ‖((eQ F r).symm : ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks (zeroForce γ b d) r) c0 (𝓕.𝔯 (zeroForce γ b d) r) (𝓕.h𝔯 (zeroForce γ b d) r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks F r) c0 (𝓕.𝔯 F r) (𝓕.h𝔯 F r)).Space)‖ ≤ A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N) ∧
        (∀ r (N' : ∀ F, ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks F r) c0 (𝓕.𝔯 F r) (𝓕.h𝔯 F r)).Space), (∀ F, SheetOperatorData.IsSheetOperator ⟨(doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r), c0, 𝓕.𝔯 F r, 𝓕.h𝔯 F r⟩ (((𝓕.W F).charts χ.χ ψ α δ).X r) (N' F)) →
          Continuous fun F => (eQ F r : ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks F r) c0 (𝓕.𝔯 F r) (𝓕.h𝔯 F r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).source (𝓕.marks (zeroForce γ b d) r) c0 (𝓕.𝔯 (zeroForce γ b d) r) (𝓕.h𝔯 (zeroForce γ b d) r)).Space).comp ((N' F).comp ((eU F r).symm : ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).Space))) ∧
        (∀ r (j : Fin γ), Continuous fun F => ((𝓕.D F).holeF r j).comp ((eU F r).symm : ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).Space)) ∧
        ∀ r (j : Fin b), Continuous fun F => ((𝓕.D F).holeH r j).comp ((eU F r).symm : ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks (zeroForce γ b d) r)).Space →L[ℝ] ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).Space) := by
  obtain ⟨A, N, hA, iso⟩ := doubling_sheet_isomorphisms γ b hα hα1.le hδ.le hδ1.le k N0 hC hc0 hΛ0 hK1
  refine ⟨A, N, hA, ?_⟩
  filter_upwards [iso, doubling_cutEndsFlat γ b hCH, doubling_sheet_transported_continuous γ b hα hα1.le hδ.le hδ1 hCZ k, doubling_full_cut_transported_continuous γ b hα hα1.le hδ.le hδ1.le hCZ k,
    doubling_half_cut_transported_continuous γ b hα hα1.le hδ.le hδ1.le hCZ k, eventually_normalized_geometry γ b (Nat.cast_nonneg k) k, eventually_matched_centres γ b]
    with d iso ends contS contF contH geo cen hd hd1 hc hc1 𝓕
  obtain ⟨_, _, iso⟩ := iso
  obtain ⟨_, _, _, _, contS⟩ := contS
  obtain ⟨_, _, _, _, contF⟩ := contF
  obtain ⟨_, _, _, _, contH⟩ := contH
  obtain ⟨_, geo⟩ := geo
  let o := zeroForce γ b d
  have nF (F : ForceBall γ b d) : ‖F.1‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp F.2
  have hz₀ : (𝓕.W o).z.val = input γ b (branchRadius γ b) d 0 := (𝓕.W o).hz
  have iso' (F : ForceBall γ b d) (r : Bool) : HasSheetIsomorphisms (doublingSheetBase γ b hd hd1 α δ) (𝓕.marks o r) (𝓕.marks F r) c0 (𝓕.h𝔯 o r) (𝓕.h𝔯 F r) (doublingMove γ b (𝓕.marks o r) F.1) (A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N) :=
    (𝓕.scale o).elim fun K₀ h => h.elim fun r₀ s₀ => (𝓕.scale F).elim fun K h => h.elim fun r1 s =>
      iso F.1 (nF F) (𝓕.W o).z (𝓕.W F).z hz₀ (𝓕.W F).hz ((𝓕.W o).κ r) ((𝓕.W F).κ r) ((𝓕.W o).G r) ((𝓕.W F).G r) ((𝓕.W o).radii r) ((𝓕.W F).radii r) (𝓕.h𝔯 o r) (𝓕.h𝔯 F r) (s₀.single r) (s.single r)
  choose eU eQ hU hQ n1 n2 n3 n4 using iso'
  refine ⟨eU, eQ, ⟨hU, hQ, n1, n2, n3, n4⟩, fun r N' hN' => ?_, fun r j => ?_, fun r j => ?_⟩
  · refine (𝓕.admissible hα hα1 hδ.le hδ1.le hc0 hC hΛ0 o (geo o.1 (nF o)) (cen hd o.1 (nF o) (𝓕.W o).z (𝓕.W o).hz) r).elim fun K h => h.elim fun r1 adm => ?_
    exact (contS (𝓕.W o).z (fun F => (𝓕.W F).z) hz₀ (fun F => (𝓕.W F).hz) ((𝓕.W o).κ r) (fun F => (𝓕.W F).κ r) ((𝓕.W o).G r) (fun F => (𝓕.W F).G r) ((𝓕.W o).radii r) (fun F => (𝓕.W F).radii r) c0 (𝓕.𝔯 o r) (fun F => 𝓕.𝔯 F r)
      (𝓕.h𝔯 o r) (fun F => 𝓕.h𝔯 F r) (fun F => 𝓕.moved F r) adm r (𝓕.chart r) (𝓕.glued r) (-(𝓕.D o).sheet r) ((𝓕.chart_eq r o).symm ▸ (𝓕.reads o).sheet r) N' (fun F => (𝓕.chart_eq r F).symm ▸ hN' F)
      (fun F => eU F r) (fun F => eQ F r) (fun F => hU F r) (fun F => hQ F r)).1
  · exact contF (𝓕.W o).z (fun F => (𝓕.W F).z) hz₀ (fun F => (𝓕.W F).hz) ((𝓕.W o).κ r) (fun F => (𝓕.W F).κ r) ((𝓕.W o).G r) (fun F => (𝓕.W F).G r) ((𝓕.W o).radii r) (fun F => (𝓕.W F).radii r) r (𝓕.chart r) (𝓕.collar r)
      (𝓕.glued r) (𝓕.collars r) (fun F => eU F r) (fun F => hU F r) j (fun F => (𝓕.D F).holeF r j) (fun F => (𝓕.collar_eq r F).symm ▸ (𝓕.reads F).holeF r j)
  · refine contH (𝓕.W o).z (fun F => (𝓕.W F).z) hz₀ (fun F => (𝓕.W F).hz) ((𝓕.W o).κ r) (fun F => (𝓕.W F).κ r) ((𝓕.W o).G r) (fun F => (𝓕.W F).G r) ((𝓕.W o).radii r) (fun F => (𝓕.W F).radii r) r (𝓕.chart r) (𝓕.collar r)
      (𝓕.glued r) (𝓕.collars r) (fun F => eU F r) (fun F => hU F r) j (fun F hF' => ?_) (fun F => (𝓕.D F).holeH r j) (fun F => (𝓕.collar_eq r F).symm ▸ (𝓕.reads F).holeH r j)
    rw [𝓕.collar_eq r ⟨F, hF'⟩]
    exact ends F (mem_closedBall_zero_iff.mp hF') (𝓕.W ⟨F, hF'⟩).z (𝓕.W ⟨F, hF'⟩).hz _ _ ((𝓕.W ⟨F, hF'⟩).near r j)


end Steklov.Realization.Analytic
