module

public import SteklovLean.Realization.Analytic.DoublingMirrorConditions
public import SteklovLean.Realization.Analytic.FullNeckMirrorValues
public import SteklovLean.Realization.Analytic.MatchedChartsMirror
public import SteklovLean.Realization.Nonlinear.MirrorSolution

@[expose] public section

/-! **The reflection of a solution is a solution, also when there are full necks** (`SurfaceCharts.Projected.mixedReflect`). The charts are mirror images in the sense of `SurfaceCharts.IsAxisMirror` under an orientation reversing involution `S`; the coefficients become `(z₁, -z₂)` at the full and
`-z` at the half necks. This extends `SurfaceCharts.Projected.reflect`, where there are no full necks. -/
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
local instance localInstance_4d1c2e9c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "flp" => SteklovLean.Realization.Flux.flip

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {πF : EF → EF} {πH : EH → EH} {ςF : ∀ i, Fin (T i).γ → Fin (T i).γ} {ςH : ∀ i, Fin (T i).β → Fin (T i).β}

theorem fullGauge_of_reflected {S S' : ℝ} (l : S' = S) (hS' : 0 < S') (hS : 0 < S) {U : NeckC2HolderJet hS'.le α} {U' : NeckC2HolderJet hS.le α} (h : U' = fullHeightTo l hS'.le hS.le α U) (g : fullGaugeCLM hS' U = 0) : fullGaugeCLM hS U' = 0 := by
  rw [h, fullGauge_fullHeightTo l hS' hS, g]
  exact Prod.ext rfl neg_zero

theorem flp_eq (q : Pl) : flp q = sheetReflect 0 q := Prod.ext rfl (zero_sub _).symm

set_option maxHeartbeats 4000000 in
omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The reflection of a solution solves the projected equation**, with full necks. -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.Projected.mixedReflect {G : SurfaceCharts EF EH I T} {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hS : Reversing S) (inv : ∀ v, S (S v) = v) (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH) (hρ : ∀ i p, 𝔯 i (cylReflect 0 p) = 𝔯 i p)
    (mir : G.IsAxisMirror SF SH R S πF πH ςF ςH) (ext : G.AreImmersedOutside SF SH R) {x x' : BrokenHeights hF hH T hR α δ}
    (s0 : ∀ e p, |heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0 p| < η) (s1 : ∀ e p, |heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 p| < η)
    (s2 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → |(SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) p| < η)
    (h : IsMixedReflectedHeight hr x x') (hx : G.Projected flow hF hH hR δ χ hα1 𝔯 x) : G.Projected flow hF hH hR δ χ hα1 𝔯 x' := by
  have turn {a b : ExteriorAmbient} (k : a = S b) : b = S a := by rw [k, inv]
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p h1 h2 => ?_, fun e => ?_, fun e => ?_⟩
  · have l := hr.lengthF e
    let p' : Icc (-SF (πF e)) (SF (πF e)) := ⟨p.1, by rw [l]; exact p.2⟩
    have a1 : |p'.1| < SF (πF e) := hp.trans_eq l.symm
    have e0 : sheetReflect 0 (p.1, φ) = (p'.1, 0 - φ) := rfl
    have k := chartCurvature_reflect fl hV hS (X := fun q => G.pF (πF e) + G.qF (πF e) (G.YF (πF e) q)) (Y := fun q => G.pF e + G.qF e (G.YF e q)) (u := heightJet (neckDN_pos (hF (πF e))).le (x.1.1 (πF e)) 0)
      (v := heightJet (neckDN_pos (hF e)).le (x'.1.1 e) 0) (c := 0) (p := (p.1, φ)) (G.aF e * Real.cosh p.1)
      (by rw [e0]; exact (ext.full (πF e) (p'.1, 0 - φ) a1).mono fun q hq => ⟨hq.1, hq.2, s0 _ _⟩) ((mir.full e (p.1, φ) hp.le).mono fun q hq => by rw [flp_eq] at hq; exact turn hq)
      (Eventually.of_forall fun q => by rw [h.full e, heightJet_fullHeightTo]; exact one_mul _)
    have b := hx.neckF (πF e) p' a1 (0 - φ)
    have v := (fullCore_reflect χ hα1 (x.1.2.1 (πF e)) (p := (p, (φ : AddCircle (2 * Real.pi)))) (p' := (p', ((0 - φ : ℝ) : AddCircle (2 * Real.pi)))) rfl (by rw [zero_sub, AddCircle.coe_neg])).trans
      (congrArg (fun z => values (articleBrokenFullCoreProfileCLM (S := SF e) χ α hα1 z) (p, (φ : AddCircle (2 * Real.pi)))) (h.coefficientF e).symm)
    have w := congrArg (fun a => chartCurvature flow (fun q => G.pF (πF e) + G.qF (πF e) (G.YF (πF e) q)) (a * Real.cosh p.1) (heightJet (neckDN_pos (hF (πF e))).le (x.1.1 (πF e)) 0) (p'.1, 0 - φ)) (mir.waistF e)
    exact k.trans (w.symm.trans (b.trans v))
  · have l := hr.lengthH e
    let p' : HalfAngularCylinder (SH (πH e)) := (⟨p.1.1, by rw [l]; exact p.1.2⟩, halfAngleNeg p.2)
    have a1 : |p'.1.1| < SH (πH e) := hp.trans_eq l.symm
    have a2 : |p'.2.1| < Real.pi / 2 := by change |-p.2.1| < _; rw [abs_neg]; exact hφ
    have e0 : sheetReflect 0 (p.1.1, p.2.1) = (p'.1.1, p'.2.1) := Prod.ext rfl (zero_sub _)
    have k := chartCurvature_reflect fl hV hS (X := fun q => 0 + G.qH (πH e) (G.YH (πH e) q)) (Y := fun q => 0 + G.qH e (G.YH e q)) (u := heightJet (neckDN_pos (hH (πH e))).le (x.1.2.2.1 (πH e)).val 0)
      (v := heightJet (neckDN_pos (hH e)).le (x'.1.2.2.1 e).val 0) (c := 0) (p := (p.1.1, p.2.1)) (G.aH e * Real.cosh p.1.1)
      (by rw [e0]; exact (ext.half (πH e) (p'.1.1, p'.2.1) a1 a2).mono fun q hq => ⟨hq.1, hq.2, s1 _ _⟩) ((mir.half e (p.1.1, p.2.1) hp.le hφ).mono fun q hq => by rw [flp_eq] at hq; exact turn hq)
      (Eventually.of_forall fun q => by rw [h.half e, heightJet_halfHeightTo]; exact one_mul _)
    have b := hx.neckH (πH e) p' a1 a2
    have v := (halfCore_reflect χ hα1 (x.1.2.2.2 (πH e)) (p := p) (p' := p') rfl rfl).trans (congrArg (fun z => values (articleBrokenHalfCoreProfileCLM (S := SH e) χ α hα1 z) p) (h.coefficientH e).symm)
    have w := congrArg (fun a => chartCurvature flow (fun q => 0 + G.qH (πH e) (G.YH (πH e) q)) (a * Real.cosh p.1.1) (heightJet (neckDN_pos (hH (πH e))).le (x.1.2.2.1 (πH e)).val 0) (p'.1.1, p'.2.1)) (mir.waistH e)
    have w0 := congrArg (fun z => chartCurvature flow (fun q => 0 + G.qH (πH e) (G.YH (πH e) q)) (G.aH e * Real.cosh p.1.1) (heightJet (neckDN_pos (hH (πH e))).le (x.1.2.2.1 (πH e)).val 0) z) e0
    exact k.trans (w0.trans (w.symm.trans (b.trans v)))
  · have o' := (hr.sheet i).outside_reflect h2
    have k := chartCurvature_reflect fl hV hS (X := G.X i) (Y := G.X i) (u := (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)) (v := (SheetHeightData.mk (T i) R hR α δ).toFun (x'.2 i)) (c := 0) (p := p) 1
      (by filter_upwards [ext.sheet i (sheetReflect 0 p) h1 o', outside_open (T i) R (p := sheetReflect 0 p) h1 o'] with q hq oq using ⟨hq.1, hq.2, s2 i q oq.1 oq.2⟩)
      ((mir.sheet i p h1 h2).mono fun q hq => by rw [flp_eq] at hq; exact turn hq)
      (by filter_upwards [outside_open (T i) R h1 h2] with q oq using h.sheet i q oq.2)
    have b := hx.sheet i (sheetReflect 0 p) h1 o'
    rw [sheetJetPoint_reflect, hρ] at b
    rw [k]
    exact b
  · exact fullGauge_of_reflected (hr.lengthF e) (neckDN_pos (hF (πF e))) (neckDN_pos (hF e)) (h.full e) (hx.gaugeF (πF e))
  · exact (congrArg (halfGaugeCLM (neckDN_pos (hH e))) (h.half e)).trans ((halfGauge_halfHeightTo (hr.lengthH e) (neckDN_pos (hH (πH e))) (neckDN_pos (hH e)) (x.1.2.2.1 (πH e))).trans ((congrArg (fun q : ℝ => -q) (hx.gaugeH (πH e))).trans neg_zero))


end Steklov.Realization.Nonlinear
