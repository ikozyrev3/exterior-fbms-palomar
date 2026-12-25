module

public import SteklovLean.Realization.Analytic.DoublingOfCharts
public import SteklovLean.Realization.Analytic.DoublingPair
public import SteklovLean.Realization.Nonlinear.MatchedLemma

@[expose] public section

/-! **The graphs of small heights over the doublings of the family are immersed.** `γ, b ≥ 1`. `ChartedDoubling.exists_freeBoundary`: one constant `ρ` for all small `d`, all forces of the ball and all members of the family with all choices of the charts of the
collars: for `‖x‖ ≤ ρ τ` the auxiliary graph of `x` has the exact free boundary, in particular its derivative is injective in all charts. `AuxiliaryEdge.injective`: at an inner point of the chart this is the condition for the
continuity of the mean curvature. `ChartedDoubling.exists_exterior`: the charts have values in the exterior of the ball. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Assembly SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_04e71421_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The graph is an immersion** at the inner points of the chart, for the chart itself and its normal. -/
theorem _root_.Steklov.Realization.Nonlinear.AuxiliaryEdge.injective {flow : Phase × ℝ → Phase} {D : Set (ℝ × ℝ)} {Y : ℝ × ℝ → ExteriorAmbient} {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : AuxiliaryEdge flow D Y u x) (hD : D ∈ 𝓝 x) :
    Injective (fderiv ℝ (auxiliaryChartGraph flow Y (chartNormal Y) u) x) := by
  obtain ⟨E, -, eq, -, G', d, inj, -⟩ := h 1 (by simp)
  rw [nhdsWithin_eq_nhds.mpr hD] at eq
  have e : auxiliaryChartGraph flow Y (chartNormal Y) u =ᶠ[𝓝 x] auxiliaryChartGraph flow E (fun z => (1 : ℝ) • unitCross (fderiv ℝ E z)) u := by
    filter_upwards [eventually_eventually_nhds.mpr eq] with y hy
    have a : Y y = E y := hy.self_of_nhds
    have b : fderiv ℝ Y y = fderiv ℝ E y := Filter.EventuallyEq.fderiv_eq hy
    simp only [auxiliaryChartGraph, chartNormal, a, b, one_smul]
  rw [e.fderiv_eq, (d.hasFDerivAt hD).fderiv]
  exact inj

/-- The charts of the surface have values in the exterior of the ball: on the closed necks (full ones for the angles `|φ| ≤ 4`) and on the closed sheets outside the open holes. -/
structure SurfaceCharts.IsExterior {EF EH I : Type} {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) : Prop where
  neckF : ∀ e, ∀ p ∈ fullBox (SF e), 1 ≤ ‖G.pF e + G.qF e (G.YF e p)‖
  neckH : ∀ e, ∀ p ∈ halfBox (SH e), 1 ≤ ‖G.qH e (G.YH e p)‖
  sheet : ∀ i p, filledDoublingA (T i).d ≤ p.1 → (∀ j, sheetHole R (T i).tF j ≤ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p) → 1 ≤ ‖G.X i p‖

namespace ChartedDoubling

/-- **The exact free boundary for all members of the family with one constant.** -/
theorem exists_freeBoundary {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {C₂ C₅ : ℝ} (hC₂ : 0 < C₂) (ρh Qh ρf Qf : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
      ∀ (S : ChartedDoubling γ b P hc hc1 flow χ.χ α C₂ ρh Qh C₅ ρf Qf F) (k : ℕ) (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) (rad : RadiiFor γ b S.X.z k κ)
        (hF : ∀ e, neckDNThreshold ≤ neckLen γ b hd F (.inl e)) (hH : ∀ e, neckDNThreshold ≤ neckLen γ b hd F (.inr e)) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
        ∀ x : BrokenHeights hF hH (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (doublingSheetMarks S.X.z (κ r) (G r))).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ, ‖x‖ ≤ ρ * referenceWaist γ b d →
          ((S.glued hd hd1 S.member.2.1.2.2.1 S.member.2.1.2.2.2.1 κ G rad).charts χ.χ ψ α δ).HasFreeBoundary hF hH (doublingSheetBase γ b hd hd1 α δ).pos δ flow x := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have hP' := hP
  obtain ⟨hr, hKf, hKh, ⟨hδs, hδs1⟩, _⟩ := hP'
  obtain ⟨ρ, hρ, free⟩ := matched_freeBoundary fl hflow hη hV γ b χ hψ h0 h1 hM hα hα1 (CZ := max C₂ C₅) (C₀ := P.C₀) hKf hKh hr hδs hδs1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have large : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |Real.log t| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [free, win, waist_eventually gp large] with d free win lg
  intro hd hd1 hc hc1 F hF S k κ G rad hNF hNH δ hδ hδ1 x hx
  have mem := S.member
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD', hg', hq, hatt, sF, sH, hRs, apart⟩, hEnds, top⟩ := mem
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  have hv := (win F hF S.X.z hz).1
  have hs1 : 1 ≤ |Real.log (referenceWaist γ b d)| := lg _ hv
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have z1 := fun r j => (S.goodF r j).2.2.1.mono ht.le (le_max_right C₂ C₅)
  have z2 := fun r j => (S.goodH r j).2.1.mono ht.le (le_max_left C₂ C₅)
  have z3 := collarPieces_of_both hC₂ ht.le hs1 di1 ((win F hF S.X.z hz).2.2.2.2.1) S.goodF S.goodH
  exact free hd hd1 hc hc1 F hF S.X.z hz (doublingSheetBase γ b hd hd1 α δ).pos hNF hNH S.X.h S.X.a S.X.B S.X.gap S.X.V S.X.v ho dataF dataH hD' hg' hq hatt S.X.s S.X.R sF sH hRs hEnds apart S.ZF S.ZH z1 z2 z3 κ G
    (fun r => (rad r).le_one) δ hδ hδ1 x hx

/-- **The surfaces of the family lie in the exterior of the ball**, read in the charts. -/
theorem exists_exterior (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) (flow : Phase × ℝ → Phase) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {C₂ C₅ : ℝ} (hC₂ : 0 < C₂) (ρh Qh ρf Qf : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
      ∀ (S : ChartedDoubling γ b P hc hc1 flow χ.χ α C₂ ρh Qh C₅ ρf Qf F) (k : ℕ) (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) (rad : RadiiFor γ b S.X.z k κ),
        (∀ e, neckDNThreshold ≤ neckLen γ b hd F (.inl e)) → (∀ e, neckDNThreshold ≤ neckLen γ b hd F (.inr e)) → ∀ δ : ℝ,
          ((S.glued hd hd1 S.member.2.1.2.2.1 S.member.2.1.2.2.2.1 κ G rad).charts χ.χ ψ α δ).IsExterior (fun e => neckLen γ b hd F (.inl e)) (fun e => neckLen γ b hd F (.inr e)) (doublingSheetBase γ b hd hd1 α δ).R := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨hr, hKf, hKh, -, _⟩ := hP
  obtain ⟨m, hm, edges⟩ := matched_edgeCharts γ b χ hψ h0 h1 hM (α := α) hα hα1 (CZ := max C₂ C₅) hKf hKh hr
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have large : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |Real.log t| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1
  filter_upwards [edges, win, waist_eventually gp large] with d edges win lg
  intro hd hd1 hc hc1 F hF S k κ G rad hNF hNH δ
  have mem := S.member
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD', hg', hq, hatt, sF, sH, hRs, apart⟩, hEnds, top⟩ := mem
  have ext : ∀ Y ∈ S.X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.2.2.2.1.2.2.1 hY
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  have hv := (win F hF S.X.z hz).1
  have hs1 : 1 ≤ |Real.log (referenceWaist γ b d)| := lg _ hv
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have z1 := fun r j => (S.goodF r j).2.2.1.mono ht.le (le_max_right C₂ C₅)
  have z2 := fun r j => (S.goodH r j).2.1.mono ht.le (le_max_left C₂ C₅)
  have z3 := collarPieces_of_both hC₂ ht.le hs1 di1 ((win F hF S.X.z hz).2.2.2.2.1) S.goodF S.goodH
  have e := edges hd hd1 hc hc1 F hF S.X.z hz hNF hNH S.X.h S.X.a S.X.B S.X.gap S.X.V S.X.v ho dataF dataH hD' hg' hq hatt ext S.ZF S.ZH z1 z2 z3 κ G
  exact ⟨fun j p hp => ext _ ((e.neckF j p hp).into.self_of_nhdsWithin hp), fun j p hp => ext _ ((e.neckH j p hp).into.self_of_nhdsWithin hp),
    fun i p h1 h2 => ext _ ((e.sheet i p h1 h2).into.self_of_nhdsWithin h1)⟩
end ChartedDoubling


end Steklov.Realization.Analytic
