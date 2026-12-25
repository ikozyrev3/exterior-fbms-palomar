module

public import SteklovLean.Realization.Nonlinear.HeightReading
public import SteklovLean.Realization.Nonlinear.PieceHeight

@[expose] public section

/-! **The local properties of the global height** at the inner points of the necks, at the points of the sheets outside the cuts, and at the cuts. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_8dbe4123_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {M : Set ExteriorAmbient} {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The setting: the auxiliary flow, the exterior surface with its unit normal and `C³` charts. -/
structure FlowSetting (M : Set ExteriorAmbient) (ν : ExteriorAmbient → ExteriorAmbient) (η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase) : Prop where
  flow : auxiliaryFlow η V β
  smooth : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)
  phases : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V
  normal : unitNormalOn M ν
  charts : ∀ X ∈ M, smoothAt M X

/-- The first derivative of a height at a point of a chart with domain `D`, edge direction `w` and rate `ρ`: the bound relative to `r`, and the Neumann condition. -/
def EdgeGradient (D : Set Pl) (w : Pl) (ρ μ r : ℝ) (Y : Pl → ExteriorAmbient) (u : Pl → ℝ) (x : Pl) : Prop :=
  ∃ L : Pl →L[ℝ] ℝ, HasFDerivWithinAt u L D x ∧ (∀ v, |L v| ≤ μ / r * (ρ * ‖v‖)) ∧ (‖Y x‖ = 1 → L w = 0)

/-- The properties of the heights on the pieces. -/
structure PieceRegular (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R m : ℝ) (r : ExteriorAmbient → ℝ) (μ : ℝ) (β : Phase × ℝ → Phase) (uN : EH → Pl → ℝ) (uS : I → Pl → ℝ) : Prop where
  neckSmooth : ∀ e (x : Pl), |x.1| < SH e → |x.2| ≤ Real.pi / 2 → ContDiffWithinAt ℝ 2 (uN e) (halfBox (SH e)) x
  neckGrad : ∀ e, ∀ x ∈ halfBox (SH e), EdgeGradient (halfBox (SH e)) (0, 1) (m * (G.aH e * Real.cosh x.1)) μ (r (G.qH e (G.YH e x))) (fun y => G.qH e (G.YH e y)) (uN e) x
  neckMean : ∀ e (x : Pl), |x.1| < SH e → |x.2| < Real.pi / 2 → mean (surfaceEntries (auxiliaryChartGraph β (fun y => G.qH e (G.YH e y)) (chartNormal fun y => G.qH e (G.YH e y)) (uN e)) x) = 0
  sheetSmooth : ∀ i (q : Pl), filledDoublingA (T i).d ≤ q.1 → (∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) → ContDiffWithinAt ℝ 2 (uS i) {q | filledDoublingA (T i).d ≤ q.1} q
  sheetGrad : ∀ i (q : Pl), filledDoublingA (T i).d ≤ q.1 → (∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) →
    EdgeGradient {q | filledDoublingA (T i).d ≤ q.1} (1, 0) (m * filledDoublingScale (T i).d q.1) μ (r (G.X i q)) (G.X i) (uS i) q
  sheetMean : ∀ i (q : Pl), filledDoublingA (T i).d < q.1 → (∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) → mean (surfaceEntries (auxiliaryChartGraph β (G.X i) (chartNormal (G.X i)) (uS i)) q) = 0

variable {ν : ExteriorAmbient → ExteriorAmbient} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {r : ExteriorAmbient → ℝ} {μ : ℝ} {w : ExteriorAmbient → ℝ}

/-- One step for the necks and the sheets: a chart with edge and a height in its normal. -/
theorem edge_isHeightAt (F : FlowSetting M ν η V β) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (small : ∀ X ∈ M, |w X| < η) (rp : ∀ X ∈ M, 0 < r X) (hμ : 0 ≤ μ) {D : Set Pl} {e : Pl} {ρ : ℝ} {Y E : Pl → ExteriorAmbient} {x : Pl} {u : Pl → ℝ} (hE : IsEdgeExtension D e ρ Y x E) (ch : InitialError.surfaceChart M E D x)
    (cu : ContDiffWithinAt ℝ 2 u D x) (hu : |u x| < η) (rd : ∀ᶠ z in 𝓝[D] x, w (Y z) = ⟪ν (Y z), unitCross (fderivWithin ℝ Y D z)⟫ * u z) (gr : EdgeGradient D e ρ μ (r (Y x)) Y u x)
    (alt : (x ∈ _root_.interior D ∧ mean (surfaceEntries (auxiliaryChartGraph β Y (chartNormal Y) u) x) = 0) ∨ ‖Y x‖ = 1) : IsHeightAt M r μ ν β w (Y x) := by
  have near := hE.deriv_near ch.convex ch.fat
  have e0 : Y x = E x := (near.self_of_nhdsWithin ch.mem).1
  have uD := uniqueDiffOn_convex ch.convex ch.fat x ch.mem
  obtain ⟨L, dL, b, nm⟩ := gr
  have eL : fderivWithin ℝ u D x = L := dL.fderivWithin uD
  have mx : E x ∈ M := chart_point ch
  rw [e0] at b nm ⊢
  refine isHeightAt_of_chart small F.flow F.smooth F.phases ext F.normal F.charts ch cu hu ?_ (fun v => ?_) ?_
  · filter_upwards [rd, near] with z h1 h2
    rw [← h2.1, h1, h2.2]; rfl
  · rw [eL]
    exact (b v).trans (mul_le_mul_of_nonneg_left (hE.lower v) (div_nonneg hμ (rp _ mx).le))
  · rcases alt with ⟨i, mz⟩ | n
    · refine .inl ⟨i, .inr fun cG => flat_of_mean cG ?_⟩
      have nh : 𝓝[D] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp i)
      have ev : Y =ᶠ[𝓝 x] E := by have k := hE.eq; rwa [nh] at k
      have eg : auxiliaryChartGraph β Y (chartNormal Y) u =ᶠ[𝓝 x] auxiliaryChartGraph β E (chartNormal E) u := by
        filter_upwards [eventually_eventually_nhds.mpr ev] with z hz
        simp only [auxiliaryChartGraph, chartNormal]
        rw [Filter.EventuallyEq.fderiv_eq hz, hz.self_of_nhds]
      rw [← mz]
      rw [surfaceEntries_congr eg.symm]
    · rw [e0] at n
      obtain ⟨l, l0, hl⟩ := hE.radial n
      refine .inr ⟨n, -l⁻¹ • e, ?_, ?_⟩
      · rw [map_smul, hl, smul_smul, neg_mul, inv_mul_cancel₀ l0, neg_one_smul]
      · rw [eL, map_smul, nm n, smul_zero]

namespace Atlas
variable (h : G.IsBrokenAtlas SF SH R m M eH) {uN : EH → Pl → ℝ} {uS : I → Pl → ℝ}
include h

theorem neck_isHeightAt (F : FlowSetting M ν η V β) (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) (P : PieceRegular G SH R m r μ β uN uS) (small : ∀ p : Piece T SH R, |pieceValue uN uS p| < η) (small' : ∀ X ∈ M, |globalHeight G SH R uN uS ν X| < η)
    (rp : ∀ X ∈ M, 0 < r X) (hμ : 0 ≤ μ) {e : EH} {x : ↥(halfBox (SH e))} (hx : |x.1.1| < SH e) : IsHeightAt M r μ ν β (globalHeight G SH R uN uS ν) (pieceMap G SH R (.inl ⟨e, x⟩)) := by
  obtain ⟨E, hE, ch⟩ := h.charts.neck_chart h.edges h.pos h.exterior h.hasCharts (h.waist e) hx x.2.2
  refine edge_isHeightAt F h.exterior small' rp hμ hE ch (P.neckSmooth e _ hx x.2.2) (small (.inl ⟨e, x⟩)) ?_ (P.neckGrad e _ x.2) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz using height_eq h one hu ho (.inl ⟨e, ⟨z, hz⟩⟩)
  · rcases x.2.2.lt_or_eq with lt | eq
    · refine .inl ⟨mem_interior_iff_mem_nhds.mpr ?_, P.neckMean e _ hx lt⟩
      filter_upwards [(continuous_fst.abs.continuousAt (x := x.1)).eventually (gt_mem_nhds hx), (continuous_snd.abs.continuousAt (x := x.1)).eventually (gt_mem_nhds lt)] with y a b using ⟨a.le, b.le⟩
    · exact .inr (h.edges.neck e _ eq)

theorem sheet_isHeightAt (F : FlowSetting M ν η V β) (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) (P : PieceRegular G SH R m r μ β uN uS) (small : ∀ p : Piece T SH R, |pieceValue uN uS p| < η) (small' : ∀ X ∈ M, |globalHeight G SH R uN uS ν X| < η)
    (rp : ∀ X ∈ M, 0 < r X) (hμ : 0 ≤ μ) {i : I} {q : ↥(sheetDom (T i) R)} (st : ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q.1) : IsHeightAt M r μ ν β (globalHeight G SH R uN uS ν) (pieceMap G SH R (.inr ⟨i, q⟩)) := by
  have hq : filledDoublingA (T i).d ≤ q.1.1 := q.2.1
  obtain ⟨E, hE, ch⟩ := h.charts.sheet_chart h.edges h.pos h.exterior h.hasCharts (filledDoublingScale_pos_all (T i).pole.le (T i).le_half) (hole_pos h i) hq q.2.2
  refine edge_isHeightAt F h.exterior small' rp hμ hE ch (P.sheetSmooth i _ hq st) (small (.inr ⟨i, q⟩)) ?_ (P.sheetGrad i _ hq st) ?_
  · have far : ∀ᶠ z in 𝓝 q.1, ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) z := eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (st j))
    filter_upwards [self_mem_nhdsWithin, far.filter_mono nhdsWithin_le_nhds] with z hz hz' using height_eq h one hu ho (.inr ⟨i, ⟨z, hz, fun j => (hz' j).le⟩⟩)
  · rcases hq.lt_or_eq with lt | eq
    · exact .inl ⟨mem_interior_iff_mem_nhds.mpr (sideSet_interior _ lt), P.sheetMean i _ lt st⟩
    · refine .inr (h.edges.sheet i _ eq.symm fun j => ?_)
      have := hole_pos h i j
      linarith [st j]
end Atlas


end Steklov.Realization.Nonlinear
