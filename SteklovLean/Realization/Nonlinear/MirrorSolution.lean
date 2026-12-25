module

public import SteklovLean.Realization.Analytic.BrokenReflectionAction
public import SteklovLean.Realization.Nonlinear.FixedPoint
public import SteklovLean.Realization.Nonlinear.ReflectCurvature

@[expose] public section

/-! **The reflection of a solution is a solution.** `SurfaceCharts.IsMirror`: the charts of a glued surface without full necks are mapped to each other by an isometry `S` that reverses the orientation. Then the reflection of a solution of the projected equation solves
the projected equation (`Projected.reflect`). -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_aefbee78_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The jet of a reflected height of a half neck.** -/
theorem heightJet_halfHeightTo {S S' : ℝ} (h : S' = S) (hS' : 0 ≤ S') (hS : 0 ≤ S) {α : ℝ≥0} (U : neckAngularInvariantJetSubmodule hS' α) (m : Fin 6) (p : Pl) :
    heightJet hS (halfHeightTo h hS' hS α U).val m p = upSign m * heightJet hS' U.val m (sheetReflect 0 p) := by
  subst h
  have e : ((sheetReflect 0 p).2 : AddCircle (2 * Real.pi)) = -(p.2 : AddCircle (2 * Real.pi)) := by
    change ((0 - p.2 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [zero_sub, AddCircle.coe_neg]
  unfold heightJet
  rw [e]
  fin_cases m
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (one_mul _).symm

theorem halfGauge_halfHeightTo {S S' : ℝ} (h : S' = S) (hS' : 0 < S') (hS : 0 < S) {α : ℝ≥0} (U : neckAngularInvariantJetSubmodule hS'.le α) :
    halfGaugeCLM hS (halfHeightTo h hS'.le hS.le α U) = -halfGaugeCLM hS' U := by
  subst h
  exact halfNeckGauge_neg hS U

theorem abs_heightJet_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (m : Fin 6) (p : Pl) : |heightJet hS U m p| ≤ ‖U‖ := (heightJet_HB hS U m univ).1 p (mem_univ p)

/-- The core profile is odd in `φ`. -/
theorem halfCore_reflect (χ : ForceProfileCutoff) {S S' : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (z : ℝ) {p : HalfAngularCylinder S} {p' : HalfAngularCylinder S'} (e1 : p'.1.1 = p.1.1) (e2 : p'.2 = halfAngleNeg p.2) :
    values (articleBrokenHalfCoreProfileCLM (S := S') χ α hα1 z) p' = values (articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 (-z)) p := by
  rw [articleBrokenHalfCoreProfileCLM_values, articleBrokenHalfCoreProfileCLM_values, e1, e2, halfAngleNeg_val, circleFirstSine_real, circleFirstSine_real, Real.sin_neg]
  ring

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {ς : EH → EH} {c : I → ℝ} {ςS : ∀ i, Fin (T i).β → Fin (T i).β}

/-- **The charts are mirror images**: `S` maps the half neck `ς e` to the half neck `e` with `φ ↦ -φ`, the sheet `i` to itself with `θ ↦ c - θ`, and the collars accordingly. Only germs at the points of the pieces are compared. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.IsMirror (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) (S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (ς : EH → EH) (c : I → ℝ) (ςS : ∀ i, Fin (T i).β → Fin (T i).β) : Prop where
  waist : ∀ e, G.aH (ς e) = G.aH e
  half : ∀ e (p : Pl), |p.1| ≤ SH e → |p.2| < Real.pi / 2 → ∀ᶠ q in 𝓝 p, 0 + G.qH e (G.YH e q) = S (0 + G.qH (ς e) (G.YH (ς e) (sheetReflect 0 q)))
  sheet : ∀ i (p : Pl), filledDoublingA (T i).d < p.1 → (T i).outside R p → ∀ᶠ q in 𝓝 p, G.X i q = S (G.X i (sheetReflect (c i) q))
  hole : ∀ i j (φ : ℝ), |φ| < Real.pi / 2 → ∀ᶠ q in 𝓝 ((0, φ) : Pl), G.ZH i j q = S (G.ZH i (ςS i j) (sheetReflect 0 q))

/-- The charts of the half necks and of the sheets are immersions into the exterior of the ball. -/
structure _root_.Steklov.Realization.Analytic.SurfaceCharts.IsImmersedExterior (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) : Prop where
  half : ∀ e (p : Pl), |p.1| < SH e → |p.2| < Real.pi / 2 → ∀ᶠ q in 𝓝 p, 1 ≤ ‖0 + G.qH e (G.YH e q)‖ ∧ Injective (fderiv ℝ (fun q => 0 + G.qH e (G.YH e q)) q)
  sheet : ∀ i (p : Pl), filledDoublingA (T i).d < p.1 → (T i).outside R p → ∀ᶠ q in 𝓝 p, 1 ≤ ‖G.X i q‖ ∧ Injective (fderiv ℝ (G.X i) q)

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem outside_open (T : ReferenceSheet) (R : ℝ) {p : Pl} (h : filledDoublingA T.d < p.1) (o : T.outside R p) : ∀ᶠ q in 𝓝 p, filledDoublingA T.d < q.1 ∧ T.outside R q := by
  have h1 : ∀ᶠ q : Pl in 𝓝 p, filledDoublingA T.d < q.1 := continuousAt_fst.eventually (lt_mem_nhds h)
  have h2 : ∀ᶠ q : Pl in 𝓝 p, ∀ j, sheetHole R T.tF j < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q :=
    eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (o.2 j))
  filter_upwards [h1, h2] with q h1 h2 using ⟨h1, h1.le, h2⟩

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The reflection of a solution solves the projected equation.** -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.Projected.reflect [IsEmpty EF] {G : SurfaceCharts EF EH I T} {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hS : Reversing S) (hr : IsBrokenReflection SH T eH ς c ςS) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) (mir : G.IsMirror SH R S ς c ςS) (ext : G.IsImmersedExterior SH R) {x x' : BrokenHeights hF hH T hR α δ}
    (s1 : ∀ e p, |heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 p| < η) (s2 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → |(SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) p| < η)
    (h : IsReflectedHeight hr x x') (hx : G.Projected flow hF hH hR δ χ hα1 𝔯 x) : G.Projected flow hF hH hR δ χ hα1 𝔯 x' := by
  have cont (c : ℝ) (p : Pl) : Tendsto (sheetReflect c) (𝓝 p) (𝓝 (sheetReflect c p)) := (contDiff_sheetReflect c (n := 0)).continuous.continuousAt
  refine ⟨fun e => isEmptyElim e, fun e p hp hφ => ?_, fun i p h1 h2 => ?_, fun e => isEmptyElim e, fun e => ?_⟩
  · have l := hr.length e
    let p' : HalfAngularCylinder (SH (ς e)) := (⟨p.1.1, by rw [l]; exact p.1.2⟩, halfAngleNeg p.2)
    have a1 : |p'.1.1| < SH (ς e) := hp.trans_eq l.symm
    have a2 : |p'.2.1| < Real.pi / 2 := by change |-p.2.1| < _; rw [abs_neg]; exact hφ
    have e0 : sheetReflect 0 (p.1.1, p.2.1) = (p'.1.1, p'.2.1) := Prod.ext rfl (zero_sub _)
    have k := chartCurvature_reflect fl hV hS (X := fun q => 0 + G.qH (ς e) (G.YH (ς e) q)) (Y := fun q => 0 + G.qH e (G.YH e q)) (u := heightJet (neckDN_pos (hH (ς e))).le (x.1.2.2.1 (ς e)).val 0)
      (v := heightJet (neckDN_pos (hH e)).le (x'.1.2.2.1 e).val 0) (c := 0) (p := (p.1.1, p.2.1)) (G.aH e * Real.cosh p.1.1)
      (by rw [e0]; exact (ext.half (ς e) (p'.1.1, p'.2.1) a1 a2).mono fun q hq => ⟨hq.1, hq.2, s1 _ _⟩) (mir.half e (p.1.1, p.2.1) hp.le hφ)
      (Eventually.of_forall fun q => by rw [h.half e, heightJet_halfHeightTo]; exact one_mul _)
    have b := hx.neckH (ς e) p' a1 a2
    have v := (halfCore_reflect χ hα1 (x.1.2.2.2 (ς e)) (p := p) (p' := p') rfl rfl).trans (congrArg (fun z => values (articleBrokenHalfCoreProfileCLM (S := SH e) χ α hα1 z) p) (h.coefficient e).symm)
    have w := congrArg (fun a => chartCurvature flow (fun q => 0 + G.qH (ς e) (G.YH (ς e) q)) (a * Real.cosh p.1.1) (heightJet (neckDN_pos (hH (ς e))).le (x.1.2.2.1 (ς e)).val 0) (p'.1.1, p'.2.1)) (mir.waist e)
    have w0 := congrArg (fun z => chartCurvature flow (fun q => 0 + G.qH (ς e) (G.YH (ς e) q)) (G.aH e * Real.cosh p.1.1) (heightJet (neckDN_pos (hH (ς e))).le (x.1.2.2.1 (ς e)).val 0) z) e0
    exact k.trans (w0.trans (w.symm.trans (b.trans v)))
  · have o' := (hr.sheet i).outside_reflect h2
    have k := chartCurvature_reflect fl hV hS (X := G.X i) (Y := G.X i) (u := (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)) (v := (SheetHeightData.mk (T i) R hR α δ).toFun (x'.2 i)) (c := c i) (p := p) 1
      (by filter_upwards [ext.sheet i (sheetReflect (c i) p) h1 o', outside_open (T i) R (p := sheetReflect (c i) p) h1 o'] with q hq oq using ⟨hq.1, hq.2, s2 i q oq.1 oq.2⟩) (mir.sheet i p h1 h2)
      (by filter_upwards [outside_open (T i) R h1 h2] with q oq using h.sheet i q oq.2)
    have b := hx.sheet i (sheetReflect (c i) p) h1 o'
    rw [sheetJetPoint_reflect, hρ] at b
    rw [k]
    exact b
  · exact (congrArg (halfGaugeCLM (neckDN_pos (hH e))) (h.half e)).trans ((halfGauge_halfHeightTo (hr.length e) (neckDN_pos (hH (ς e))) (neckDN_pos (hH e)) (x.1.2.2.1 (ς e))).trans ((congrArg (fun q : ℝ => -q) (hx.gaugeH (ς e))).trans neg_zero))


end Steklov.Realization.Nonlinear
