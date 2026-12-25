module

public import SteklovLean.Realization.Analytic.DoublingMaps
public import SteklovLean.Realization.Analytic.DoublingOperatorContinuity
public import SteklovLean.Realization.Analytic.DoublingPairSame
public import SteklovLean.Realization.Analytic.NormTransport

@[expose] public section

/-! **The maps, the changes of variables and the solutions of a `DoublingPair`** from the statements of `exists_doublingPair` and `doubling_glued_operator_continuous`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Assembly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_a9888077_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} {𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k} {flow : Phase × ℝ → Phase} {s r K : ℝ}


theorem exists_maps {ε sF : ForceBall γ b d → ℝ} (h : 𝓕.HasOperators ε sF) (h' : 𝓕.HasRemainders flow r K) (hs : ∀ F, 2 * sF F ≤ s) : ∃ m : 𝓕.CurvatureMaps flow s r K, ∀ F, m.f F 0 = 0 := by
  have h1 : ∀ F, ∃ 𝒜 : 𝓕.Heights F ≃L[ℝ] 𝓕.Data F, (∀ x y, 𝓕.IsImage F x y ↔ 𝒜 x = y) ∧ ∀ y, ‖𝒜.symm y‖ ≤ 2 * sF F * ‖y‖ := fun F => (h F).2
  have h2 : ∀ F, ∃ f : 𝓕.Heights F → 𝓕.Data F, f 0 = 0 ∧ (∀ x, ‖x‖ ≤ r → 𝓕.IsRemainder flow F x (f x)) ∧ QuadraticMap r K f := h'
  choose 𝒜 im inv using h1
  choose f f0 rd q using h2
  exact ⟨⟨𝒜, im, fun F y => (inv F y).trans (mul_le_mul_of_nonneg_right (hs F) (norm_nonneg _)), f, rd, q⟩, f0⟩

/-- The transport of the operators in the norms of the family. -/
theorem Transport.norm {M : ℝ} (h : 𝓕.Transport M) : NormTransports (A := 𝓕.Heights) (B := 𝓕.Data) (A₀ := 𝓕.Heights (zeroForce γ b d)) (B₀ := 𝓕.Data (zeroForce γ b d)) 𝓕.IsImage
    (fun F => IsHeightTransport (B := doublingSheetBase γ b hd hd1 α δ) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks F) (hF₀ := 𝓕.hF (zeroForce γ b d)) (hH₀ := 𝓕.hH (zeroForce γ b d)) (hF := 𝓕.hF F) (hH := 𝓕.hH F) (fun r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1))
    (fun F => IsDataTransport (B := doublingSheetBase γ b hd hd1 α δ) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks F) (𝔯₀ := 𝓕.𝔯 (zeroForce γ b d)) (𝔯 := 𝓕.𝔯 F) (h𝔯₀ := 𝓕.h𝔯 (zeroForce γ b d)) (h𝔯 := 𝓕.h𝔯 F) (fun r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1)) M :=
  normTransports_of_continuous (B := doublingSheetBase γ b hd hd1 α δ) (m₀ := 𝓕.marks (zeroForce γ b d)) (m := 𝓕.marks) (hF₀ := 𝓕.hF (zeroForce γ b d)) (hH₀ := 𝓕.hH (zeroForce γ b d)) (hF := 𝓕.hF) (hH := 𝓕.hH) (𝔯₀ := 𝓕.𝔯 (zeroForce γ b d)) (𝔯 := 𝓕.𝔯) (h𝔯₀ := 𝓕.h𝔯 (zeroForce γ b d)) (h𝔯 := 𝓕.h𝔯)
    (Φ := fun F r => doublingMove γ b (𝓕.marks (zeroForce γ b d) r) F.1) 𝓕.IsImage h
theorem Transport.exists_transports {A : ∀ F, 𝓕.Heights F ≃L[ℝ] 𝓕.Data F} (hA : ∀ F x, 𝓕.IsImage F x (A F x)) {M : ℝ} (h : 𝓕.Transport M) : Nonempty (𝓕.Transports A M) := by
  obtain ⟨eX, eY, ⟨h1, h2⟩, ⟨n1, n2, n3, n4⟩, c⟩ := Transport.norm h (fun F => (A F : 𝓕.Heights F →L[ℝ] 𝓕.Data F)) hA
  exact ⟨⟨eX, eY, ⟨h1, h2⟩, n1, n2, n3, n4, c⟩⟩

/-- **The solutions of the projected equation** for all forces. -/
theorem CurvatureMaps.exists_solution (m : 𝓕.CurvatureMaps flow s r K) (f0 : ∀ F, m.f F 0 = 0) (hs : 0 ≤ s) (hK : 0 ≤ K) {R s₀ : ℝ} (hR : 0 ≤ R) (hr : R ≤ r) (sm : 4 * s * K * R ≤ 1) (hi : 𝓕.HasInitial flow s₀ R) (e : s = 2 * s₀) (F : ForceBall γ b d) :
    ∃ u : 𝓕.Heights F, ‖u‖ ≤ R ∧ 𝓕.IsSolution flow F u ∧ (m.𝒜 F u).2.2 = 0 := by
  obtain ⟨Y, hY, nY⟩ := hi F
  have cB : CompleteSpace (𝓕.Data F) := completeSpace_brokenData _ _ _ _ _ _ _ _ _
  have cA : CompleteSpace (𝓕.Heights F) := (completeSpace_congr (e := (m.𝒜 F).toEquiv) (m.𝒜 F).isUniformEmbedding).mpr cB
  obtain ⟨x, ⟨nx, ex⟩, -⟩ := quadratic_solve (m.𝒜 F) hs hK (m.inv F) (f0 F) (m.quad F) hR hr sm (Y := Y) (by rw [e]; linarith)
  have h : 𝓕.IsCurvature flow F x Y := ex ▸ m.reads F (nx.trans hr)
  have j : (m.𝒜 F x).2.2 + (m.f F x).2.2 = Y.2.2 := congrArg (fun q : 𝓕.Data F => q.2.2) ex
  refine ⟨x, nx, projected_of_reads _ h hY, ?_⟩
  rw [(m.remainder F x (nx.trans hr)).jumps, add_zero] at j
  exact j.trans hY.jumps
end DoublingOperatorFamily

namespace DoublingPair
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {P : DoublingParameters} {C₂ ρh Qh C₅ ρf Qf : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {α' : ℝ≥0} {hα1' : (α' : ℝ) ≤ 1} {δ δ' K1 c0 : ℝ} {k k' : ℕ}
  {𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k'}


/-- The solutions for the larger exponent solve the equation in the smaller one, without jumps. -/
theorem Same.solution {s r K s' r' K' : ℝ} (mL : 𝓠.low.CurvatureMaps flow s r K) (mH : 𝓠.high.CurvatureMaps flow s' r' K') (ah : 𝓠.high.AreAdmissible) {F : ForceBall γ b d} {x : 𝓠.low.Heights F} {u : 𝓠.high.Heights F} (h : 𝓠.Same F x u)
    (hu : 𝓠.high.IsSolution flow F u) (j : (mH.𝒜 F u).2.2 = 0) : 𝓠.low.IsSolution flow F x ∧ (mL.𝒜 F x).2.2 = 0 := by
  obtain ⟨K, r1, a⟩ := ah F
  constructor
  · exact SameHeights.projected (hβ1 := hα1') (G := (𝓠.high.W F).charts χ.χ ψ α' δ') h hu fun i p h1 h2 => ((a i).scale_pos (SheetOperatorData.mem_domain (O := ⟨(doublingSheetBase γ b hd hd1 α' δ').sheet (𝓠.high.marks F i), c0, 𝓠.high.𝔯 F i, 𝓠.high.h𝔯 F i⟩) ⟨h1.le, fun j => (h2.2 j).le⟩)).ne'
  · exact SameHeights.jumps_zero (hβ1 := hα1') (G := (𝓠.high.W F).charts χ.χ ψ α' δ') h (𝓠.low.reads F) (𝓠.high.reads F) ((mL.image F x _).mpr rfl) ((mH.image F u _).mpr rfl) j

/-- **The inclusion of the spaces of the larger exponent.** `B` bounds the inverse radii of both norms. -/
theorem exists_same (hα : 0 < (α : ℝ)) (hαα : α ≤ α') (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (hδ1 : δ' ≤ 1) (al : 𝓠.low.AreAdmissible) (ah : 𝓠.high.AreAdmissible) {B : ℝ} (hB : 1 ≤ B)
    (b1 : k * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ k ≤ B) (b2 : k' * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ k' ≤ B) (F : ForceBall γ b d) (u : 𝓠.high.Heights F) :
    ∃ x : 𝓠.low.Heights F, 𝓠.Same F x u ∧ ‖x‖ ≤ 26738688000 * B ^ 4 * (48 * (2 * ‖u‖)) := by
  obtain ⟨K, r1, a⟩ := al F
  obtain ⟨K', r1', a'⟩ := ah F
  have inv {x : ℝ} (h0 : 0 < x) (h : x⁻¹ ≤ B) : 1 / B ≤ x := by
    rw [one_div]; exact inv_le_of_inv_le₀ h0 h
  have w (r : Bool) := SheetOperatorData.Admissible.pieces (a r)
  have w' (r : Bool) := SheetOperatorData.Admissible.pieces (a' r)
  have hT : 0 ≤ filledDoublingT d + 12 := by
    have h0 := filledDoublingA_nonneg hd1
    have h1 := (a true).far 0
    have h2 := (a true).top 0
    change filledDoublingA d + 1 ≤ _ at h1
    change _ < filledDoublingT d + 12 at h2
    linarith
  exact exists_sameHeights (T := fun r => ((doublingSheetBase γ b hd hd1 α' δ').sheet (𝓠.high.marks F r)).T) (hF := 𝓠.hF F) (hH := 𝓠.hH F) (hR := (doublingSheetBase γ b hd hd1 α' δ').pos) (𝓠.κ F) (𝓠.G F) hα hαα hα1' hδ hδδ hδ1 hB w' w
    (fun r j => inv (((w' r).hole_pos j).trans ((𝓠.rad' F r).above j)) (((𝓠.rad' F r).inv_le j).trans b2)) (fun r j => inv (((w r).hole_pos j).trans ((𝓠.rad F r).above j)) (((𝓠.rad F r).inv_le j).trans b1)) (fun _ => hT) u
end DoublingPair


end Steklov.Realization.Analytic
