module

public import SteklovLean.Realization.Assembly.ActualInverse
public import SteklovLean.Realization.Assembly.MatchRegular
public import SteklovLean.Realization.Assembly.OneHeight

@[expose] public section

/-! **Every element of `X_M` is `C²` across the cuts.** For `x ∈ G.globalHeights` (matching 2-jets in the sense of `CutJetMatch`, no equation) the height formed by the pieces is of class `C²` in the coordinates of every full cut, and of every half cut up to the end points on the sphere. In particular `HalfCutsRegular` holds on `X_M`. -/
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
local instance localInstance_dbc9f49d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The height at a full cut in the coordinates of the cut. -/
def fullCutHeight (hF : ∀ e, neckDNThreshold ≤ SF e) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (x : BrokenHeights hF hH T hR α δ) (p : EF × Bool) (g : Pl → Pl) (z : Pl) : ℝ :=
  if z.1 ≤ 0 then endSign p.2 * heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) 0 (g z)
  else (SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1) (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R z)

/-- The regularity at a full cut in given coordinates `g` of the cut. -/
theorem fullCutHeight_regular {e₀ R₀ : ℝ} {G : SurfaceCharts EF EH I T} (hα : 0 < (α : ℝ)) (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) {x : BrokenHeights hF hH T hR α δ} (hx : G.IsGlobal hF hH hR δ eF eH x) (p : EF × Bool) {φ : ℝ} {g : Pl → Pl}
    (C : RegularCut (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) (G.ZF (eF p).1 (eF p).2) g (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R)
      (endSign p.2) (SF p.1) φ {q | filledDoublingA (T (eF p).1).d < q.1 ∧ (T (eF p).1).outside R q}) : ContDiffAt ℝ 2 (fullCutHeight hF eF x p g) (0, φ) := by
  obtain ⟨h3, Z, c, c0', c1', hZ, hc⟩ := cuts.full p
  have far : filledDoublingA (T (eF p).1).d + (T (eF p).1).κ (.inl (eF p).2) ≤ ((T (eF p).1).tF (eF p).2).val := by linarith [hc.collarOne, hc.high]
  have l0 : 0 < filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val := filledDoublingScale_pos_all (T (eF p).1).pole.le (T (eF p).1).le_half _
  obtain ⟨Gv, sG, eG⟩ := fullHeight_extension (SheetHeightData.mk (T (eF p).1) R hR α δ) hα (eF p).2 hc.collarSize far (x.2 (eF p).1) φ
  refine glued_of_cutMatch (H := SheetHeightData.mk (T (eF p).1) R hR α δ) (j := .inl (eF p).2) C hc.sign (neckDN_pos (hF p.1)) (fun z => log_hole_polar hR l0 z) (x.1.1 p.1) (x.2 (eF p).1) sG (Eventually.of_forall eG) (Eventually.of_forall fun ψ => ⟨?_, hc.collarSize⟩) (Eventually.of_forall fun ψ => hx.full p ψ)
  have h0 : 0 < sheetHole R (T (eF p).1).tF (.inl (eF p).2) := (SheetHeightData.mk (T (eF p).1) R hR α δ).hole_pos _
  have h1 := hc.collarSize
  have e := (SheetHeightData.mk (T (eF p).1) R hR α δ).exp_cut (.inl (eF p).2) ψ
  change filledDoublingA (T (eF p).1).d < ((T (eF p).1).tF (eF p).2).val + Real.exp (-((SheetHeightData.mk (T (eF p).1) R hR α δ).cut (.inl (eF p).2) ψ).1) * Real.cos ψ
  rw [e]
  change filledDoublingA (T (eF p).1).d < ((T (eF p).1).tF (eF p).2).val + sheetHole R (T (eF p).1).tF (.inl (eF p).2) * Real.cos ψ
  nlinarith [Real.neg_one_le_cos ψ]

/-- **Full cuts.** -/
theorem globalHeights_full_regular {e₁ R₁ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (hR₁ : R₁ ≤ 1 / 4) (he1 : e₀ ≤ e₁) (hr1 : R₀ ≤ R₁) {G : SurfaceCharts EF EH I T} (hα : 0 < (α : ℝ)) (cuts : CutsPlaced G SF SH R eF eH e₀ R₀)
    {x : BrokenHeights hF hH T hR α δ} (hx : G.IsGlobal hF hH hR δ eF eH x) (p : EF × Bool) (φ : ℝ) :
    ∃ g : Pl → Pl, RegularCut (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) (G.ZF (eF p).1 (eF p).2) g (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R)
      (endSign p.2) (SF p.1) φ {q | filledDoublingA (T (eF p).1).d < q.1 ∧ (T (eF p).1).outside R q} ∧ ContDiffAt ℝ 2 (fullCutHeight hF eF x p g) (0, φ) := by
  obtain ⟨h3, Z, c, c0', c1', hZ, hc⟩ := cuts.full p
  have hc' : IsFullCut (T (eF p).1) c0' c1' (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Z (eF p).2 (G.aF p.1) (SF p.1) (endSign p.2) R e₁ R₁ := by
    obtain ⟨ε, h1, h2, h3⟩ := hc.collar
    exact { hc with small := hc.small.trans hr1, collar := ⟨ε, h1, h2.trans he1, h3⟩ }
  have C := (HF _ c c0' c1' _ _ Z _ _ _ _ R hc' φ).1
  rw [← hZ] at C
  exact ⟨_, C, fullCutHeight_regular hα cuts hx p C⟩

/-- **Half cuts**, up to the end points. -/
theorem globalHeights_half_regular {e₂ R₂ K₀ e₀ R₀ : ℝ} (HH : Wide.HalfCutConstants K₀ e₂ R₂) (he2 : e₀ ≤ e₂) (hr2 : R₀ ≤ R₂) {G : SurfaceCharts EF EH I T} (hα : 0 < (α : ℝ)) (hκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j)
    {x : BrokenHeights hF hH T hR α δ} (hx : G.IsGlobal hF hH hR δ eF eH x) (p : EH × Bool) {Z : ℂ → ExteriorAmbient} {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    (hc : Wide.IsHalfCut (T (eH p).1) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Z (eH p).2 θ L (G.aH p.1) (SH p.1) (endSign p.2) R e₀ R₀) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    ContDiffWithinAt ℝ 2 (cutHeight hH eH x p (cutChange L (G.aH p.1) (endSign p.2) R Z)) {z | |z.2| ≤ Real.pi / 2} (0, φ) := by
  obtain ⟨-, reg, cl⟩ := HH _ _ _ Z _ θ L _ _ _ R (hc.mono he2 hr2)
  have cn : 0 < filledDoublingC (T (eH p).1).d := lt_of_lt_of_le (by norm_num) hc.lower
  have em (z : Pl) : cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R z = centrePolar (sheetTau (T (eH p).1).tF (.inr (eH p).2)) (mixAngle (T (eH p).1).θF (T (eH p).1).θH (.inr (eH p).2)) (-(z.1 + Real.log (sheetHole R (T (eH p).1).tF (.inr (eH p).2))), z.2) := by
    have e := log_hole_polar (t := Real.artanh (filledDoublingC (T (eH p).1).d)) (θ := (T (eH p).1).θH (eH p).2) hR cn z
    have e2 : sheetHole (β := (T (eH p).1).β) R (T (eH p).1).tF (.inr (eH p).2) = R / filledDoublingC (T (eH p).1).d := by rw [← filledDoublingScale_side (T (eH p).1).pole.le (T (eH p).1).le_half]; rfl
    rw [e2]
    exact e
  have h0 : 0 < sheetHole R (T (eH p).1).tF (.inr (eH p).2) := (SheetHeightData.mk (T (eH p).1) R hR α δ).hole_pos _
  have inner : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → ContDiffAt ℝ 2 (cutHeight hH eH x p (cutChange L (G.aH p.1) (endSign p.2) R Z)) (0, ψ) := fun ψ hψ => by
    have near : ∀ᶠ z in 𝓝 ψ, |z| < Real.pi / 2 := (isOpen_lt continuous_abs continuous_const).mem_nhds hψ
    have near' : ∀ᶠ z in 𝓝 ((0, ψ) : Pl), |z.2| < Real.pi / 2 := (continuous_snd.tendsto ((0, ψ) : Pl)).eventually near
    obtain ⟨Gv, sG, eG⟩ := sheetHeight_extension (SheetHeightData.mk (T (eH p).1) R hR α δ) hα (eH p).2 hc.collarSize (x.2 (eH p).1) hψ.le
    refine glued_of_cutMatch (H := SheetHeightData.mk (T (eH p).1) R hR α δ) (j := .inr (eH p).2) (reg ψ hψ).1 hc.sign (neckDN_pos (hH p.1)) em (x.1.2.2.1 p.1).val (x.2 (eH p).1) sG (near'.mono fun z hz z0 => eG z ⟨z0, hz.le⟩) (near.mono fun z hz => ⟨?_, hc.collarSize⟩) (near.mono fun z hz => by simpa only [zero_add] using hx.half p z hz)
    have e := (SheetHeightData.mk (T (eH p).1) R hR α δ).exp_cut (.inr (eH p).2) z
    change filledDoublingA (T (eH p).1).d < filledDoublingA (T (eH p).1).d + Real.exp (-((SheetHeightData.mk (T (eH p).1) R hR α δ).cut (.inr (eH p).2) z).1) * Real.cos z
    rw [e]
    have := mul_pos h0 (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz))
    change filledDoublingA (T (eH p).1).d < filledDoublingA (T (eH p).1).d + sheetHole R (T (eH p).1).tF (.inr (eH p).2) * Real.cos z
    linarith
  obtain ⟨g0, sg, ev⟩ := cl φ hφ
  refine glued_height_closed (neckDN_pos (hH p.1)) hc.sign (x.1.2.2.1 p.1).val inner hφ sg (fun ψ hψ => (cl ψ hψ).1) (ev.mono fun _ h => h.1) (fun ψ hψ => ?_)
    (sheetHeight_extension (SheetHeightData.mk (T (eH p).1) R hR α δ) hα (eH p).2 hc.collarSize (x.2 (eH p).1) hφ)
  have k := half_value hκ hx p hψ
  rw [cutCircle_half] at k
  exact k


end Steklov.Realization.Nonlinear
