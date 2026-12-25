module

public import SteklovLean.Realization.Analytic.ContinuousTransport
public import SteklovLean.Realization.Analytic.DoublingSurfaceSheets
public import SteklovLean.Realization.Analytic.GluedSheetOperators

@[expose] public section

/-! **lem:continuity for the doubling with `γ, b ≥ 1`: the whole operator.** For one constructed surface for each force of the ball `|F| ≤ d²` the operators, transported to the broken spaces of the force `0`, are continuous in the
force in the operator norm. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_f3491489_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k)

/-- The operator on the sheet `r`, read off from the glued operator. -/
theorem exists_sheet (F : ForceBall γ b d) (𝒜 : BrokenHeights (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ →L[ℝ] BrokenData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e)))
    (h : ∀ x, (𝓕.D F).IsGluedImage (doublingEquiv γ) (doublingEquiv b) χ hα1 x (𝒜 x)) (r : Bool) {K r1 Kκ : ℝ} (adm : (sheetOperatorData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) r).Admissible C Λ0 K r1 Kκ) :
    ∃ N : (sheetOperatorData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) r).Space →L[ℝ] (sheetOperatorData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) r).src.Space, (sheetOperatorData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) r).IsSheetOperator (((𝓕.W F).charts χ.χ ψ α δ).X r) N ∧ ∀ x : BrokenHeights (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ, (𝒜 x).2.1 r = N (x.2 r) :=
  PieceDifferences.exists_sheetOperator (𝓕.reads F) h r adm
/-- **The operators of the family are continuous in the force**: for glued operators `𝒜 F` of all surfaces of the family there are isomorphisms onto the broken spaces of the force `0`, given by `neckStretch` on the necks and `doublingMove` on the sheets, all norms at most `M`, for which the transported
operator is continuous in the operator norm. -/
def Transport (M : ℝ) : Prop :=
  ∀ (𝒜 : ∀ F, BrokenHeights (𝓕.hF F) (𝓕.hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos (doublingSheetBase γ b hd hd1 α δ).α (doublingSheetBase γ b hd hd1 α δ).δ →L[ℝ]
        BrokenData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos (doublingSheetBase γ b hd hd1 α δ).α (doublingSheetBase γ b hd hd1 α δ).δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e))), (∀ F x, (𝓕.D F).IsGluedImage (doublingEquiv γ) (doublingEquiv b) χ hα1 x (𝒜 F x)) →
        HasContinuousTransport (B := (doublingSheetBase γ b hd hd1 α δ)) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks) (𝓕.hF (zeroForce γ b d)) (𝓕.hH (zeroForce γ b d)) (𝓕.h𝔯 (zeroForce γ b d)) (fun F r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) 𝒜 M
end DoublingOperatorFamily

/-- **lem:continuity, the operator of the doubling with `γ, b ≥ 1`.** Let `𝓕` be a family with one constructed surface for each force of the ball; no continuity of the choice is assumed. There are isomorphisms `eX F`, `eY F` to the
broken spaces of the force `0`, given by `neckStretch` on the necks and by `doublingMove` on the sheets, all norms at most `20·512³ + A (d⁻¹ (1 + |log R|))ᴺ`, such that `eY F ∘ 𝒜 F ∘ (eX F)⁻¹` is continuous in `F` in the operator norm. -/
theorem doubling_glued_operator_continuous (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (N0 k : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0)
    (Kf Kh r₃ : ℝ) {CZ CH : ℝ} (hCZ : 0 < CZ) (hCH : 0 ≤ CH) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
      (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1.le δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k),
        𝓕.Transport (20 * 512 ^ 3 + A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N) := by
  obtain ⟨A, N, hA, sheets⟩ := doubling_surface_sheets γ b χ ψ hα hα1 hδ hδ1 N0 k hC hK1 hΛ0 hc0 Kf Kh r₃ hCZ hCH
  obtain ⟨C₀, l, links⟩ := doubling_sheet_links γ b hα hα1.le hδ.le hδ1.le k
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  refine ⟨A, N, hA, ?_⟩
  filter_upwards [sheets, links, doubling_neck_links γ b, doubling_lengths_eq γ b, doubling_stretch_bounds γ b, doubling_glued_necks_continuous γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM hα hα1 Kf Kh,
    matchedCharts_isDoublingNecks γ b χ.χ ψ α Kf Kh, eventually_normalized_geometry γ b (Nat.cast_nonneg k) k, eventually_matched_centres γ b] with d sheets links neckLinks lens str necks isNecks geo cen hd hd1 hc hc1 𝓕
  obtain ⟨_, _, links⟩ := links
  obtain ⟨_, geo⟩ := geo
  have nF (F : ForceBall γ b d) : ‖F.1‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp F.2
  have hz₀ : (𝓕.W (zeroForce γ b d)).z.val = input γ b (branchRadius γ b) d 0 := (𝓕.W (zeroForce γ b d)).hz
  refine (sheets hd hd1 hc hc1 𝓕).elim fun eU h => h.elim fun eQ h => ?_
  have hU := h.1.1
  have hQ := h.1.2.1
  have n1 := h.1.2.2.1
  have n2 := h.1.2.2.2.1
  have n3 := h.1.2.2.2.2.1
  have n4 := h.1.2.2.2.2.2
  have cS := h.2.1
  have cHF := h.2.2.1
  have cHH := h.2.2.2
  have adm (F : ForceBall γ b d) (r : Bool) := 𝓕.admissible hα hα1 hδ.le hδ1.le hc0 hC hΛ0 F (geo F.1 (nF F)) (cen hd F.1 (nF F) (𝓕.W F).z (𝓕.W F).hz) r
  choose Ka ra adm' using adm
  have far (r : Bool) (j : Fin γ) : filledDoublingA d + 1 ≤ ((𝓕.marks (zeroForce γ b d) r).tF j).val := (adm' (zeroForce γ b d) r).far j
  -- the necks
  choose kn Ln using fun (F : ForceBall γ b d) => neckLinks hd F.1 (nF F)
  have h0' : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := nF (zeroForce γ b d)
  have h2F (e : Fin γ) : 2 < neckLen γ b hd (zeroForce γ b d).1 (.inl e) := ((str.1 e).1).trans_eq ((lens hd 0 h0').1 e)
  have h2H (e : Fin b) : 2 < neckLen γ b hd (zeroForce γ b d).1 (.inr e) := ((str.2 e).1).trans_eq ((lens hd 0 h0').2 e)
  have cN := necks (fun e => neckLen γ b hd (zeroForce γ b d).1 (.inl e)) (fun e => neckLen γ b hd (zeroForce γ b d).1 (.inr e)) (fun e => ((lens hd 0 h0').1 e).symm) (fun e => ((lens hd 0 h0').2 e).symm)
    (fun F e => neckLen γ b hd F.1 (.inl e)) (fun F e => neckLen γ b hd F.1 (.inr e)) (fun F e => ((lens hd F.1 (nF F)).1 e).symm) (fun F e => ((lens hd F.1 (nF F)).2 e).symm)
    (fun e => neckDN_pos (𝓕.hF (zeroForce γ b d) e)) (fun e => neckDN_pos (𝓕.hH (zeroForce γ b d) e)) 𝓕.hF 𝓕.hH (fun e F => kn F (.inl e)) (fun e F => kn F (.inr e)) (fun e F => Ln F (.inl e)) (fun e F => Ln F (.inr e)) 𝓕.D (fun F => (𝓕.W F).charts χ.χ ψ α δ) 𝓕.reads
    (fun F => isNecks hd hd1 hc hc1 F.1 (nF F) (𝓕.W F).z (𝓕.W F).hz (fun e => neckDN_pos (𝓕.hF F e)) (fun e => neckDN_pos (𝓕.hH F e)) (𝓕.W F).h (𝓕.W F).a (𝓕.W F).B (𝓕.W F).gap (𝓕.W F).P (𝓕.W F).v (𝓕.W F).dataF (𝓕.W F).dataH _ _ _ _)
  -- the isomorphisms
  have X0 : 0 ≤ A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N := by have := abs_nonneg (Real.log (doublingSheetBase γ b hd hd1 α δ).R); positivity
  have M0 : 20 * 512 ^ 3 ≤ 20 * 512 ^ 3 + A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N := by linarith
  have MA : A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N ≤ 20 * 512 ^ 3 + A * (d⁻¹ * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|)) ^ N := by linarith [show (0 : ℝ) ≤ 20 * 512 ^ 3 by norm_num]
  have lk (F : ForceBall γ b d) (r : Bool) := (links F.1 (nF F) (𝓕.W (zeroForce γ b d)).z (𝓕.W F).z hz₀ (𝓕.W F).hz ((𝓕.W (zeroForce γ b d)).κ r) ((𝓕.W F).κ r) ((𝓕.W (zeroForce γ b d)).G r) ((𝓕.W F).G r) ((𝓕.W (zeroForce γ b d)).radii r) ((𝓕.W F).radii r)).2.1
  have key := hasContinuousTransport_of_pieces (B := (doublingSheetBase γ b hd hd1 α δ)) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks) (hF₀ := 𝓕.hF (zeroForce γ b d)) (hH₀ := 𝓕.hH (zeroForce γ b d)) (𝔯₀ := 𝓕.𝔯 (zeroForce γ b d)) (𝔯 := 𝓕.𝔯) (hF := 𝓕.hF) (hH := 𝓕.hH) (h𝔯₀ := 𝓕.h𝔯 (zeroForce γ b d)) (h𝔯 := 𝓕.h𝔯) (c0 := c0) (fun F e => Ln F (.inl e)) (fun F e => Ln F (.inr e)) hα1.le (Φ := fun F r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) h2F h2H χ (eF := doublingEquiv γ) (eH := doublingEquiv b) (zeroForce γ b d)
    lk far 𝓕.D
  intro 𝒜 h𝒜
  have ops (F : ForceBall γ b d) (r : Bool) := 𝓕.exists_sheet F (𝒜 F) (h𝒜 F) r (adm' F r)
  choose Nm hN hN' using ops
  exact key 𝒜 h𝒜 cN.1 cN.2.1 cN.2.2.1 cN.2.2.2 M0 eU eQ hU hQ (fun F r => (n1 F r).trans MA) (fun F r => (n2 F r).trans MA) (fun F r => (n3 F r).trans MA) (fun F r => (n4 F r).trans MA) Nm (fun F x r => hN' F r x)
    (fun r => cS r (fun F => Nm F r) (fun F => hN F r)) cHF cHH


end Steklov.Realization.Analytic
