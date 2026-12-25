module

public import SteklovLean.Realization.Analytic.BrokenExponentJumps
public import SteklovLean.Realization.Analytic.HeightExponent
public import SteklovLean.Realization.Nonlinear.FixedPoint

@[expose] public section

/-! **Solutions of a larger exponent are solutions of a smaller one.** One surface, exponents `α ≤ β`, weights `δ ≤ δ'` and two choices of the radii of the norm. Every broken height of exponent `β` is a broken height of exponent `α`, the
same function on every piece, with the norm multiplied at most by a constant times `K⁴`; if it solves the projected equation without jumps, the same holds for the smaller exponent. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets Nonlinear
open SteklovLean.Realization.Finite
local instance localInstance_cd029485_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ} {G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)}
  {R : ℝ} {hR : 0 < R} {α β : ℝ≥0} {δ δ' : ℝ}


/-- **The inclusion of the broken spaces.** -/
theorem exists_sameHeights (κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ) (G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)) {K : ℝ} (hα : 0 < (α : ℝ)) (hαβ : α ≤ β) (hβ : (β : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (hδ1 : δ' ≤ 1) (hK : 1 ≤ K)
    (hP : ∀ i, SheetPieces (filledDoublingA (T i).d) (filledDoublingT (T i).d + 12) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (T i).κ)
    (hP' : ∀ i, SheetPieces (filledDoublingA (T i).d) (filledDoublingT (T i).d + 12) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (κ' i))
    (hκ : ∀ i j, 1 / K ≤ (T i).κ j) (hκ' : ∀ i j, 1 / K ≤ κ' i j) (hS : ∀ i, 0 ≤ filledDoublingT (T i).d + 12) (u : BrokenHeights hF hH T hR β δ') :
    ∃ x : BrokenHeights hF hH (reradius T κ' G') hR α δ, SameHeights x u ∧ ‖x‖ ≤ 26738688000 * K ^ 4 * (48 * (2 * ‖u‖)) := by
  choose v v1 v2 using fun i => SheetHeightData.exists_lower (κ' i) (G' i) hR hα hαβ hβ hδ hδδ hδ1 hK (hP i) (hP' i) (hκ i) (hκ' i) (hS i) (u.2 i)
  have K1 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have n0 := norm_nonneg u
  have B0 : 2 * ‖u‖ ≤ 26738688000 * K ^ 4 * (48 * (2 * ‖u‖)) := by nlinarith
  have B1 : 0 ≤ 26738688000 * K ^ 4 * (48 * (2 * ‖u‖)) := by positivity
  have a1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have a2 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  have b1 : ‖u.1.1‖ ≤ ‖u‖ := (norm_fst_le u.1).trans a1
  have b2 : ‖u.1.2‖ ≤ ‖u‖ := (norm_snd_le u.1).trans a1
  have b3 : ‖u.1.2.1‖ ≤ ‖u‖ := (norm_fst_le u.1.2).trans b2
  have b4 : ‖u.1.2.2‖ ≤ ‖u‖ := (norm_snd_le u.1.2).trans b2
  have b5 : ‖u.1.2.2.1‖ ≤ ‖u‖ := (norm_fst_le u.1.2.2).trans b4
  have b6 : ‖u.1.2.2.2‖ ≤ ‖u‖ := (norm_snd_le u.1.2.2).trans b4
  refine ⟨((fun e => lowerJet (neckDN_pos (hF e)).le hαβ (u.1.1 e), u.1.2.1, fun e => lowerHalfJet (neckDN_pos (hH e)) hαβ (u.1.2.2.1 e), u.1.2.2.2), v),
    ⟨fun e => heightJet_lowerJet _ hαβ _, rfl, fun e => heightJet_lowerJet _ hαβ _, rfl, v1⟩, ?_⟩
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨by change ‖u.1.2.1‖ ≤ _; linarith, norm_prod_le_iff.mpr ⟨?_, by change ‖u.1.2.2.2‖ ≤ _; linarith⟩⟩⟩, ?_⟩
  · exact (pi_norm_le_iff_of_nonneg B1).mpr fun e => (norm_lowerJet_le _ hαβ _).trans (by have := norm_le_pi_norm u.1.1 e; linarith)
  · exact (pi_norm_le_iff_of_nonneg B1).mpr fun e => (norm_lowerJet_le (neckDN_pos (hH e)).le hαβ (u.1.2.2.1 e).val).trans (by have : ‖(u.1.2.2.1 e).val‖ ≤ _ := norm_le_pi_norm u.1.2.2.1 e; linarith)
  · exact (pi_norm_le_iff_of_nonneg B1).mpr fun i => (v2 i).trans (by have := norm_le_pi_norm u.2 i; gcongr; linarith)

section projected
variable {c0 c0' : ℝ} {𝔯 𝔯' : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {hβ1 : (β : ℝ) ≤ 1}
  {x : BrokenHeights hF hH (reradius T κ' G') hR α δ} {u : BrokenHeights hF hH T hR β δ'} {G : SurfaceCharts EF EH I T}
  {flow : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient}

theorem fullGauge_eq {S : ℝ} (hS : 0 < S) {U : NeckC2HolderJet hS.le α} {V : NeckC2HolderJet hS.le β} (h : heightJet hS.le U = heightJet hS.le V) : fullGaugeCLM hS U = fullGaugeCLM hS V := by
  have k (p : AngularCylinder S) : values U.val.1 p = values V.val.1 p := by
    obtain ⟨t, φ⟩ := p
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φ
    have a := congrFun (congrFun h 0) (t.1, φ)
    simp only [heightJet, projIcc_val] at a
    exact a
  have e : values U.val.1 = values V.val.1 := by ext p; exact k p
  rw [fullGaugeCLM_apply, fullGaugeCLM_apply]
  have g (s : Bool) : fullNeckGauge hS U s = fullNeckGauge hS V s := by
    unfold fullNeckGauge
    refine congrArg (fun f => 2 * continuousAngularMomentCLM s 1 f) ?_
    ext θ
    exact k _
  rw [g, g]

theorem halfGauge_eq {S : ℝ} (hS : 0 < S) {U : neckAngularInvariantJetSubmodule hS.le α} {V : neckAngularInvariantJetSubmodule hS.le β} (h : heightJet hS.le U.val = heightJet hS.le V.val) : halfGaugeCLM hS U = halfGaugeCLM hS V := by
  have k (t : Icc (-S) S) (φ : ℝ) : values U.val.val.1 (t, (φ : AddCircle (2 * Real.pi))) = values V.val.val.1 (t, (φ : AddCircle (2 * Real.pi))) := by
    have a := congrFun (congrFun h 0) (t.1, φ)
    simp only [heightJet, projIcc_val] at a
    exact a
  change halfNeckGauge hS U.val = halfNeckGauge hS V.val
  unfold halfNeckGauge
  simp only [k]

theorem halfProfile_eq {S : ℝ} {z z' : ℝ} (h : z = z') (p : HalfAngularCylinder S) : values (articleBrokenHalfCoreProfileCLM (S := S) χ β hβ1 z') p = values (articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z) p := by
  rw [articleBrokenHalfCoreProfileCLM_values, articleBrokenHalfCoreProfileCLM_values, h]

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The projected equation does not depend on the exponent.** -/
theorem SameHeights.projected (h : SameHeights x u) (hu : G.Projected flow hF hH hR δ' χ hβ1 𝔯' u) (hr : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯' i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) :
    (G.reradius κ' G').Projected flow hF hH hR δ χ hα1 𝔯 x := by
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p h1 h2 => ?_, fun e => ?_, fun e => ?_⟩
  · have a := hu.neckF e p hp φ
    rw [articleBrokenFullCoreProfileCLM_values] at a ⊢
    rw [h.neckF e, h.zF]
    exact a
  · exact (congrArg (fun J : Fin 6 → ℝ × ℝ → ℝ => chartCurvature flow (fun q => 0 + G.qH e (G.YH e q)) (G.aH e * Real.cosh p.1.1) (J 0) (p.1.1, p.2.1)) (h.neckH e)).trans
      ((hu.neckH e p hp hφ).trans (halfProfile_eq (congrFun h.zH e) p))
  · have a := (mul_eq_zero.mp (hu.sheet i p h1 h2)).resolve_left (pow_ne_zero 2 (hr i p h1 h2))
    rw [← h.sheet i] at a
    exact mul_eq_zero_of_right _ a
  · exact (fullGauge_eq _ (h.neckF e)).trans (hu.gaugeF e)
  · exact (halfGauge_eq _ (h.neckH e)).trans (hu.gaugeH e)
variable {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {h𝔯' : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯' i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {D : PieceDifferences hF hH (reradius T κ' G') hR α δ c0 𝔯 h𝔯} {D' : PieceDifferences hF hH T hR β δ' c0' 𝔯' h𝔯'}

end projected


end Steklov.Realization.Analytic
