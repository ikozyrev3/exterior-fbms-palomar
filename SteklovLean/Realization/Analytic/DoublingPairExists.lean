module

public import SteklovLean.Realization.Analytic.DoublingOfCharts
public import SteklovLean.Realization.Analytic.DoublingPair
public import SteklovLean.Realization.Analytic.HolderExponent

@[expose] public section

/-! **The family for two exponents exists.** `γ, b ≥ 1`. For all small `d` there is a `DoublingPair` with operators and remainder maps for both exponents; for the larger one also the initial error and the radius of prop:projected are given. All
constants do not depend on `d` and the force. -/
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
local instance localInstance_47293ebd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem exists_doublingPair {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α α' : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hα' : 0 < (α' : ℝ)) (hα1' : (α' : ℝ) < 1) (hαα : α ≤ α') {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ' : 0 < δ') (hδ1' : δ' < 1) {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ P : DoublingParameters, P.Admissible ∧ ∃ (C₂ ρh Qh C₅ ρf Qf K1 E ρ D E' ρ' D' Cs : ℝ) (p k p' N k' : ℕ), (0 < C₂ ∧ 0 < C₅) ∧ 1 ≤ K1 ∧ (0 ≤ E ∧ 0 < ρ ∧ 0 ≤ D) ∧ (0 ≤ E' ∧ 0 < ρ' ∧ 0 ≤ D' ∧ 0 < Cs) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
        (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1.le α' hα1'.le δ δ' K1 c0 k k'),
        (∀ F r p, 𝓠.𝔯 F r (cylReflect 0 p) = 𝓠.𝔯 F r p) ∧
        let τ := referenceWaist γ b d
        let R := Cs * |Real.log τ| ^ N * τ ^ 2
        (𝓠.low.HasOperators (fun _ => E * Real.sqrt τ * |Real.log τ| ^ p) (fun F => k * (normalizedData (branchRadius γ b) hd F.1 τ).s ^ k) ∧ 𝓠.low.HasRemainders flow (ρ * τ) (D / τ)) ∧
        (𝓠.high.HasOperators (fun _ => E' * Real.sqrt τ * |Real.log τ| ^ p') (fun _ => k' * |Real.log τ| ^ k') ∧ 𝓠.high.HasRemainders flow (ρ' * τ) (D' / τ)) ∧
        𝓠.high.AreAdmissible ∧ 𝓠.high.HasInitial flow (k' * |Real.log τ| ^ k') R ∧ R ≤ ρ' * τ ∧ 8 * (k' * |Real.log τ| ^ k') * (D' / τ) * R ≤ 1 := by
  obtain ⟨P, hP, mem⟩ := doubling_members_exist γ b hα' hα1' (profile_cutoff χ)
  obtain ⟨C₂, ρh, Qh, C₅, ρf, Qf, hC₂, hρh, hQh, hC₅, hρf, hQf, collars⟩ := matched_collar_charts fl hflow hη hV γ b hα' hα1' P.K P.L P.r
  obtain ⟨K1, hK1, scales⟩ := exists_moved_scales γ b
  obtain ⟨E, ρ, D, p, k, hE, hρ, hD, low⟩ := matched_nonlinear_of_charts fl hflow hη hV γ b χ hψ h0 h1 hM hα hα1 hδ hδ1 20 (by norm_num : (1 : ℝ) ≤ 12) hK1 (by norm_num : (0 : ℝ) ≤ 12) hc0 (4 * P.K) (4 * P.L) P.r hC₂ hρh hQh hC₅ hρf hQf
  obtain ⟨E', ρ', D', Cs, p', N, k', hE', hρ', hD', hCs, high⟩ := doubling_of_charts fl hflow hη hV γ b χ hψ h0 h1 hM hα' hα1' hP hδ' hδ1' 20 (by norm_num : (1 : ℝ) ≤ 12) hK1 (by norm_num : (0 : ℝ) ≤ 12) hc0 hC₂ hρh hQh hC₅ hρf hQf
  refine ⟨P, hP, C₂, ρh, Qh, C₅, ρf, Qf, K1, E, ρ, D, E', ρ', D', Cs, p, k, p', N, k', ⟨hC₂, hC₅⟩, hK1, ⟨hE, hρ, hD⟩, ⟨hE', hρ', hD', hCs⟩, ?_⟩
  filter_upwards [mem, collars, scales k, low, high] with d mem collars scales low high
  obtain ⟨hd, hd1, hc, hc1, low⟩ := low
  obtain ⟨_, _, collars⟩ := collars
  obtain ⟨_, _, scales⟩ := scales
  obtain ⟨_, _, high⟩ := high
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  have nF (F : ForceBall γ b d) : ‖F.1‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp F.2
  have ex (F : ForceBall γ b d) : Nonempty (ChartedDoubling γ b P hc hc1 flow χ.χ α' C₂ ρh Qh C₅ ρf Qf F.1) := by
    obtain ⟨X, hX⟩ := mem F.1 (nF F)
    obtain ⟨ZF, ZH, gF, gH⟩ := collars F.1 (nF F) X.z hX.2.1.1 X.h X.a X.B X.gap X.V X.v hX.2.1.2.2.1 hX.2.1.2.2.2.1
    exact ⟨⟨X, hX, ZF, ZH, gF, gH⟩⟩
  let S : ∀ F : ForceBall γ b d, ChartedDoubling γ b P hc hc1 flow χ.χ α' C₂ ρh Qh C₅ ρf Qf F.1 := fun F => (ex F).some
  have dF (F : ForceBall γ b d) (i) := fullMatchedData_exponent ht hP.2.1.le hα (NNReal.coe_le_coe.mpr hαα) ((S F).member.2.1.2.2.1 i)
  have dH (F : ForceBall γ b d) (j) := forcedHalfData_exponent ht hP.2.2.1.le hα (NNReal.coe_le_coe.mpr hαα) ((S F).member.2.1.2.2.2.1 j)
  choose hR hF hH low using fun F : ForceBall γ b d => low F.1 (nF F) (S F).X.z (S F).member.2.1.1
  choose κ G _ rad low using fun F : ForceBall γ b d => low F (S F).X.h (S F).X.a (S F).X.B (S F).X.gap (S F).X.V (S F).X.v (dF F) (dH F) (S F).ZF (S F).ZH (S F).goodF (S F).goodH
  choose hR' hF' hH' high using fun F : ForceBall γ b d => high F.1 (nF F) (S F).X (S F).member
  choose κ' G' _ rad' high using fun F : ForceBall γ b d => high F (S F).ZF (S F).ZH (S F).goodF (S F).goodH
  obtain ⟨𝔯, sym, sc⟩ := scales (fun F => (S F).X.z) (fun F => (S F).member.2.1.1) κ G rad
  obtain ⟨p1, p2, p3⟩ := sc κ G α δ
  obtain ⟨_, _, q3⟩ := sc κ' G' α' δ'
  choose K r1 fam using p3
  choose K' r1' fam' using q3
  have lo := fun F => low F (𝔯 F) (p1 F) (fam F)
  have hi := fun F => high F (𝔯 F) (p1 F) (fam' F)
  choose D₁ rd iso using fun F => (lo F).1.exists_isomorphism
  choose D₂ rd' iso' using fun F => (hi F).1.exists_isomorphism
  refine ⟨hd, hd1, hc, hc1, ⟨S, dF, dH, κ, G, rad, κ', G', rad', hF, hH, 𝔯, p1, p2, fun F => ⟨K F, r1 F, fam F⟩, D₁, rd, D₂, rd'⟩, sym, ⟨iso, fun F => (lo F).2⟩, ⟨iso', fun F => (hi F).2.1⟩, fun F => ⟨K' F, r1' F, (hi F).2.2.1⟩, fun F => (hi F).2.2.2.1, ?_, ?_⟩
  · exact (hi (zeroForce γ b d)).2.2.2.2.1
  · exact (hi (zeroForce γ b d)).2.2.2.2.2


end Steklov.Realization.Analytic
