module

public import SteklovLean.Realization.Analytic.BrokenExponentTransport
public import SteklovLean.Realization.Analytic.DoublingResidual
public import SteklovLean.Realization.Analytic.SameSourcesPoints

@[expose] public section

/-! **One height and one source on the doublings of a pair, in two exponents.** `γ, b ≥ 1`. For a `DoublingPair` a height of the family for the larger exponent is a height of the family for the smaller one; the changes of variables to the force `0` and the readings of the projected equation agree. -/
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
local instance localInstance_e340dcf6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

namespace DoublingPair
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {P : DoublingParameters} {C₂ ρh Qh C₅ ρf Qf : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {α' : ℝ≥0} {hα1' : (α' : ℝ) ≤ 1} {δ δ' K1 c0 : ℝ} {k k' : ℕ}
  (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k')

/-- The heights `x` and `u` are the same functions on the surface of the force `F`. -/
def Same (F : ForceBall γ b d) (x : 𝓠.low.Heights F) (u : 𝓠.high.Heights F) : Prop :=
  SameHeights (T := fun r => ((doublingSheetBase γ b hd hd1 α' δ').sheet (𝓠.high.marks F r)).T) (κ' := 𝓠.κ F) (G' := 𝓠.G F) (hR := (doublingSheetBase γ b hd hd1 α' δ').pos) (hF := 𝓠.hF F) (hH := 𝓠.hH F) (α := α) (β := α') (δ := δ) (δ' := δ') x u

/-- The data `y` and `v` have the same sources on the surface of the force `F`. -/
def SameData (F : ForceBall γ b d) (y : 𝓠.low.Data F) (v : 𝓠.high.Data F) : Prop :=
  SameSources (T := fun r => ((doublingSheetBase γ b hd hd1 α' δ').sheet (𝓠.high.marks F r)).T) (κ' := 𝓠.κ F) (G' := 𝓠.G F) (hR := (doublingSheetBase γ b hd hd1 α' δ').pos) (α := α) (β := α') (δ := δ) (δ' := δ') (c0 := c0) (𝔯 := 𝓠.𝔯 F) (h𝔯 := 𝓠.h𝔯 F)
    (SF := fun e => neckLen γ b hd F.1 (.inl e)) (SH := fun e => neckLen γ b hd F.1 (.inr e)) y v

variable {𝓠}
theorem Same.transport (hαα : α ≤ α') {eX : ∀ F, 𝓠.low.Heights F ≃L[ℝ] 𝓠.low.Heights (zeroForce γ b d)} {eY : ∀ F, 𝓠.low.Data F ≃L[ℝ] 𝓠.low.Data (zeroForce γ b d)} {eX' : ∀ F, 𝓠.high.Heights F ≃L[ℝ] 𝓠.high.Heights (zeroForce γ b d)}
    {eY' : ∀ F, 𝓠.high.Data F ≃L[ℝ] 𝓠.high.Data (zeroForce γ b d)} (t : 𝓠.low.IsTransport eX eY) (t' : 𝓠.high.IsTransport eX' eY') (lk : 𝓠.high.HasLinks) {F : ForceBall γ b d} {x : 𝓠.low.Heights F} {u : 𝓠.high.Heights F} (h : 𝓠.Same F x u) :
    𝓠.Same (zeroForce γ b d) (eX F x) (eX' F u) := by
  choose kn Ln using lk.neck
  exact SameHeights.transport (B := doublingSheetBase γ b hd hd1 α' δ') (α := α) (δ := δ) (m₀ := 𝓠.high.marks (zeroForce γ b d)) (m := 𝓠.high.marks F) (κ := 𝓠.κ F) (G := 𝓠.G F) (κ₀ := 𝓠.κ (zeroForce γ b d)) (G₀ := 𝓠.G (zeroForce γ b d)) hαα (fun e => Ln F (.inl e)) (fun e => Ln F (.inr e)) (t.height F) (t'.height F) h

theorem Same.transport_symm (hαα : α ≤ α') {eX : ∀ F, 𝓠.low.Heights F ≃L[ℝ] 𝓠.low.Heights (zeroForce γ b d)} {eY : ∀ F, 𝓠.low.Data F ≃L[ℝ] 𝓠.low.Data (zeroForce γ b d)} {eX' : ∀ F, 𝓠.high.Heights F ≃L[ℝ] 𝓠.high.Heights (zeroForce γ b d)}
    {eY' : ∀ F, 𝓠.high.Data F ≃L[ℝ] 𝓠.high.Data (zeroForce γ b d)} (t : 𝓠.low.IsTransport eX eY) (t' : 𝓠.high.IsTransport eX' eY') (lk : 𝓠.high.HasLinks) (inc : ∀ F, ∀ u : 𝓠.high.Heights F, ∃ x : 𝓠.low.Heights F, 𝓠.Same F x u)
    {x₀ : 𝓠.low.Heights (zeroForce γ b d)} {u₀ : 𝓠.high.Heights (zeroForce γ b d)} (h : 𝓠.Same (zeroForce γ b d) x₀ u₀) (F : ForceBall γ b d) : 𝓠.Same F ((eX F).symm x₀) ((eX' F).symm u₀) := by
  obtain ⟨x, hx⟩ := inc F ((eX' F).symm u₀)
  have a := hx.transport hαα t t' lk
  rw [(eX' F).apply_symm_apply u₀] at a
  have e : eX F x = x₀ := SameHeights.unique a h
  have e' : (eX F).symm x₀ = x := by rw [← e, (eX F).symm_apply_apply]
  rw [e']
  exact hx

theorem SameData.transport {eX : ∀ F, 𝓠.low.Heights F ≃L[ℝ] 𝓠.low.Heights (zeroForce γ b d)} {eY : ∀ F, 𝓠.low.Data F ≃L[ℝ] 𝓠.low.Data (zeroForce γ b d)} {eX' : ∀ F, 𝓠.high.Heights F ≃L[ℝ] 𝓠.high.Heights (zeroForce γ b d)}
    {eY' : ∀ F, 𝓠.high.Data F ≃L[ℝ] 𝓠.high.Data (zeroForce γ b d)} (t : 𝓠.low.IsTransport eX eY) (t' : 𝓠.high.IsTransport eX' eY') (lk : 𝓠.high.HasLinks) {F : ForceBall γ b d} {y : 𝓠.low.Data F} {v : 𝓠.high.Data F} (h : 𝓠.SameData F y v) :
    𝓠.SameData (zeroForce γ b d) (eY F y) (eY' F v) := by
  choose kn Ln using lk.neck
  choose Cs Ks Ls using lk.sheet
  refine SameSources.transport (B := doublingSheetBase γ b hd hd1 α' δ') (α := α) (δ := δ) (m₀ := 𝓠.high.marks (zeroForce γ b d)) (m := 𝓠.high.marks F) (κ := 𝓠.κ F) (G := 𝓠.G F) (κ₀ := 𝓠.κ (zeroForce γ b d)) (G₀ := 𝓠.G (zeroForce γ b d)) (fun e => Ln F (.inl e)) (fun e => Ln F (.inr e)) (fun r p hp => ?_) (t.data F) (t'.data F) h
  obtain ⟨p, -, hp0, -, rfl, -⟩ := exists_lifts p p
  obtain ⟨s, f, H, hSh, -, hr⟩ := (Ls F r).exists_map
  have hp' (j) : sheetHole (doublingSheetBase γ b hd hd1 α' δ').R (𝓠.high.marks (zeroForce γ b d) r).tF j ≤ holeDist (sheetTau (𝓠.high.marks (zeroForce γ b d) r).tF j) (mixAngle (𝓠.high.marks (zeroForce γ b d) r).θF (𝓠.high.marks (zeroForce γ b d) r).θH j) p := by
    rw [← centreDist_sheetJetPoint _ _ hp0]
    exact hp j
  have m := (Ls F r).mapsTo ⟨hp0, hp'⟩
  change cylinderMap (filledDoublingA d) (doublingMove γ b (𝓠.high.marks (zeroForce γ b d) r) F.1) (sheetJetPoint (filledDoublingA d) p) ∈ _
  rw [H.cylinderMap_apply hp0]
  exact fun j => (m.2 j).trans_eq (centreDist_sheetJetPoint _ _ m.1).symm

/-- One height gives the same data in both families. -/
theorem Same.data (al : 𝓠.low.AreAdmissible) (ah : 𝓠.high.AreAdmissible) {F : ForceBall γ b d} {x : 𝓠.low.Heights F} {u : 𝓠.high.Heights F} (h : 𝓠.Same F x u) {r : 𝓠.low.Data F} {r' : 𝓠.high.Data F}
    (hr : ((𝓠.low.W F).charts χ.χ ψ α δ).ReadsEquation flow (𝓠.low.hF F) (𝓠.low.hH F) χ hα1 x r) (hr' : ((𝓠.high.W F).charts χ.χ ψ α' δ').ReadsEquation flow (𝓠.high.hF F) (𝓠.high.hH F) χ hα1' u r') : 𝓠.SameData F r r' := by
  obtain ⟨K, r1, a⟩ := al F
  obtain ⟨K', r1', a'⟩ := ah F
  exact SameHeights.sameSources (hβ1 := hα1') a a' (G := (𝓠.high.W F).charts χ.χ ψ α' δ') h hr hr'
end DoublingPair


end Steklov.Realization.Analytic
