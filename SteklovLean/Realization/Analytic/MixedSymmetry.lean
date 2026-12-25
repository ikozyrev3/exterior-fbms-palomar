module

public import SteklovLean.Realization.Analytic.MixedJumpReflect

@[expose] public section

/-! **The coefficients of the solution are symmetric** (`coefficients_symmetric`). The reflection of the solution on a mirror symmetric surface with full necks is again a solution without jumps. If the solution is unique among those of the size of the reflection, it is equal to its reflection, and
the coefficients satisfy `z_e = (z₁, -z₂)_{π e}` at the full necks and `z_e = -z_{π e}` at the half necks. -/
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
local instance localInstance_4336022d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {πF : EF → EF} {πH : EH → EH} {ςF : ∀ i, Fin (T i).γ → Fin (T i).γ} {ςH : ∀ i, Fin (T i).β → Fin (T i).β}

theorem neckF_value_le (x : BrokenHeights hF hH T hR α δ) (e : EF) (p : Pl) : |heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0 p| ≤ ‖x‖ :=
  (abs_heightJet_le _ _ 0 p).trans ((norm_le_pi_norm x.1.1 e).trans ((norm_fst_le x.1).trans (norm_fst_le x)))

theorem neckH_value_le (x : BrokenHeights hF hH T hR α δ) (e : EH) (p : Pl) : |heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 p| ≤ ‖x‖ :=
  (abs_heightJet_le _ _ 0 p).trans (((norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans (norm_snd_le x.1)))).trans (norm_fst_le x))

/-- The heights on the sheets are less than `η` if `2 ‖x‖ < η`. -/
theorem sheet_value_lt {η : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i, 0 ≤ filledDoublingA (T i).d) (x : BrokenHeights hF hH T hR α δ) (small : 2 * ‖x‖ < η) (i : I) (p : Pl) (h1 : filledDoublingA (T i).d < p.1) (h2 : (T i).outside R p) :
    |(SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) p| < η := by
  have n0 := norm_nonneg x
  let H := SheetHeightData.mk (T i) R hR α δ
  have b2 : ‖x.2 i‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  have b : |H.toFun (x.2 i) p| ≤ (1 + Real.exp (-δ * p.1)) * ((‖x‖ + η / 2) / 2) := (H.bound_of_lt (M := (‖x‖ + η / 2) / 2) (b2.trans_lt (by linarith))).value_le (H.isHeight (x.2 i)).periodic H.hole_pos ⟨h2.1, fun j => (h2.2 j).le⟩
  have b1 : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hδ ((hd i).trans h1.le); linarith)
  change |H.toFun (x.2 i) p| < η
  nlinarith

/-- **The solution is equal to its reflection**, if it is unique; so its coefficients are symmetric. -/
theorem coefficients_symmetric {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hS : Reversing S) (inv : ∀ v, S (S v) = v) (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH)
    (hρ : ∀ i p, 𝔯 i (cylReflect 0 p) = 𝔯 i p) (mir : G.IsAxisMirror SF SH R S πF πH ςF ςH) (ext : G.AreImmersedOutside SF SH R) (cen : ∀ e, ‖G.pF (πF e)‖ = ‖G.pF e‖) (far : CutsApart T R)
    {x x' : BrokenHeights hF hH T hR α δ} (hδ : 0 ≤ δ) (hd : ∀ i, 0 ≤ filledDoublingA (T i).d) (small : 2 * ‖x‖ < η) (h : IsMixedReflectedHeight hr x x')
    (comm : ∀ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y → IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataMixReflect hr hρ y)) (hx : G.Projected flow hF hH hR δ χ hα1 𝔯 x)
    (hy : ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x y ∧ y.2.2 = 0)
    (un : G.Projected flow hF hH hR δ χ hα1 𝔯 x' ∧ (∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x' y ∧ y.2.2 = 0) → x' = x) :
    (∀ e, x.1.2.1 (πF e) = coefficientReflect (x.1.2.1 e)) ∧ ∀ e, x.1.2.2.2 (πH e) = -x.1.2.2.2 e := by
  have n0 := norm_nonneg x
  have p' : G.Projected flow hF hH hR δ χ hα1 𝔯 x' := SurfaceCharts.Projected.mixedReflect fl hV hS inv hr hρ mir ext (fun e p => (neckF_value_le x e p).trans_lt (by linarith)) (fun e p => (neckH_value_le x e p).trans_lt (by linarith)) (sheet_value_lt hδ hd x small) h hx
  obtain ⟨y, y1, y2⟩ := hy
  have k := un ⟨p', gluedImage_mixedReflect hD inv hr hρ mir cen far h comm y1 y2⟩
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have k1 := h.coefficientF e
    rw [k] at k1
    rw [k1]
    exact Prod.ext rfl (neg_neg _).symm
  · have k1 := h.coefficientH e
    rw [k] at k1
    rw [k1, neg_neg]


end Steklov.Realization.Nonlinear
