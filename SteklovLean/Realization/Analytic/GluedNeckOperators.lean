module

public import SteklovLean.Realization.Analytic.DoublingNeckLengths
public import SteklovLean.Realization.Analytic.DoublingNeckTransport
public import SteklovLean.Realization.Analytic.NeckCatenoidConormal

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The neck operators of a glued surface.** The fields `neckF`, `neckH`, `endF`, `endH` of `PieceDifferences.Reads` say that the operators of the necks and the conormals at their ends read the placed charts `P + Q Y`, in the sense of
`IsNeckOperator`, `IsHalfNeckOperator`, `IsNeckTrace`, `IsHalfNeckTrace`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph Collar
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_c1ec0f5b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The auxiliary conormal of the placed chart. -/
theorem aux_rigid (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (q : ℝ × ℝ) (u : Fin 6 → ℝ) (c w : ℝ) :
    c * (w / articleAuxiliaryRadialOmegaAmbient (P + Q (Y q)) * conormal (entries (jetOf Y) (neckFactor P Q Y) q) u) =
      c * w * (aux1 (chartEntries (fun q => P + Q (Y q)) q) * u 1 + aux2 (chartEntries (fun q => P + Q (Y q)) q) * u 2) := by
  have e : chartEntries (fun q => P + Q (Y q)) q (.inr 0) = articleAuxiliaryRadialOmegaAmbient (P + Q (Y q)) := by
    simp [chartEntries, entries, scalarJet, jetOf, scalarEmb]
  rw [← conormal_rigid P Q Y q u, conormal, aux1, aux2, e]
  ring

section
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}

/-- The placed charts of the necks. -/
def SurfaceCharts.placedF (G : SurfaceCharts EF EH I T) (e : EF) (q : ℝ × ℝ) : ExteriorAmbient := G.pF e + G.qF e (G.YF e q)
def SurfaceCharts.placedH (G : SurfaceCharts EF EH I T) (e : EH) (q : ℝ × ℝ) : ExteriorAmbient := 0 + G.qH e (G.YH e q)

variable {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {hα1 : (α : ℝ) ≤ 1} {G : SurfaceCharts EF EH I T} (H : D.Reads hα1 G)
include H

theorem PieceDifferences.Reads.neckF_operator (e : EF) : IsNeckOperator (neckDN_pos (hF e)) (fun p => (G.aF e * Real.cosh p.1.1) ^ 2) (G.placedF e) (neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 + D.neckF e) :=
  fun U p hp φ => (H.neckF e U p hp φ).trans (congrArg (fun x : ℝ => (G.aF e * Real.cosh p.1) ^ 2 * x) (conjJacobi_rigid _ _ _ _ _).symm)

theorem PieceDifferences.Reads.neckH_operator (e : EH) : IsHalfNeckOperator (neckDN_pos (hH e)) (neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α).subtypeL (fun p => (G.aH e * Real.cosh p.1.1) ^ 2) (G.placedH e)
    (articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) α hα1 + D.neckH e) :=
  fun U p hp hφ => (H.neckH e U p hp hφ).trans (congrArg (fun x : ℝ => (G.aH e * Real.cosh p.1.1) ^ 2 * x) (conjJacobi_rigid _ _ _ _ _).symm)

theorem PieceDifferences.Reads.endF_trace (e : EF) (r : Bool) : let t := cylinderEndpoint (neckDN_pos (hF e)) r
    IsNeckTrace (neckDN_pos (hF e)) (ContinuousLinearMap.id ℝ _) t (G.aF e * Real.cosh t.1 * articleAuxiliaryRadialOmegaAmbient (G.pF e + G.qF e (bridgeCentre false))) (G.placedF e)
      (neckC2RadialTraceCLM (neckDN_pos (hF e)).le α t + D.endF e r) :=
  fun U φ => (H.endF e r U φ).trans (aux_rigid _ _ _ _ _ _ _)

theorem PieceDifferences.Reads.endH_trace (e : EH) (r : Bool) : let t := cylinderEndpoint (neckDN_pos (hH e)) r
    IsHalfNeckTrace (neckDN_pos (hH e)) (neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α).subtypeL t (G.aH e * Real.cosh t.1 * articleAuxiliaryRadialOmegaAmbient (0 + G.qH e (bridgeCentre true))) (G.placedH e)
      (neckHalfC1RadialTraceCLM (neckDN_pos (hH e)).le α t + D.endH e r) :=
  fun U x hx => (H.endH e r U x hx).trans (aux_rigid _ _ _ _ _ _ _)
end
/-! The theorems of `DoublingNeckTransport` for the necks counted by `Fin γ`, `Fin b`, with the lengths given up to equality and charts given on the ball of forces only. -/

theorem doubling_full_neck_family (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : Fin γ) (S₀ : ℝ) (_ : S₀ = fullLength γ b d (residue γ i) 0) (hS : 0 < S₀) (len : ForceBall γ b d → ℝ) (_ : ∀ F, len F = fullLength γ b d (residue γ i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsFullNeckChart (γ := γ) (b := b) χ ψ α K d (residue γ i) F (X F)) (pos : ∀ F : ForceBall γ b d, 0 < len F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
        (T : ∀ F : ForceBall γ b d, ↥(NeckC2HolderJet (pos F).le α) →L[ℝ] AngularSource (len F) α)
        (_ : ∀ F : ForceBall γ b d, IsNeckOperator (pos F) (fun p => (fullWaist γ b d (residue γ i) F * Real.cosh p.1.1) ^ 2) (X F) (T F)),
        Continuous fun F : ForceBall γ b d => neckConj (L F) ha1.le hS (pos F) (T F) := by
  filter_upwards [doubling_stretch_bounds γ b, doubling_full_neck_transported γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d str main
  intro i S₀ hS₀ hS len hlen X hX pos k L T hT
  obtain rfl : len = fun F : ForceBall γ b d => fullLength γ b d (residue γ i) F := funext hlen
  obtain ⟨h2, str⟩ := str.1 i
  rw [← hS₀] at h2 str
  classical
  let X' : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient := fun F => if h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then X ⟨F, h⟩ else 0
  have eX (F : ForceBall γ b d) : X' F = X F := dif_pos F.2
  exact main (residue γ i) S₀ h2 hS str X' (fun F hF => (eX ⟨F, hF⟩).symm ▸ hX ⟨F, hF⟩) pos k L T fun F => (eX F).symm ▸ hT F

theorem doubling_half_neck_family (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : Fin b) (S₀ : ℝ) (_ : S₀ = halfLength γ b d (residue b i) 0) (hS : 0 < S₀) (len : ForceBall γ b d → ℝ) (_ : ∀ F, len F = halfLength γ b d (residue b i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsHalfNeckChart (γ := γ) (b := b) χ ψ α K' d (residue b i) F (X F)) (pos : ∀ F : ForceBall γ b d, 0 < len F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
        {E : ForceBall γ b d → Type*} [∀ F : ForceBall γ b d, NormedAddCommGroup (E F)] [∀ F : ForceBall γ b d, NormedSpace ℝ (E F)] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
        (r : ∀ F : ForceBall γ b d, E F →L[ℝ] ↥(NeckC2HolderJet (pos F).le α)) (r₀ : E₀ →L[ℝ] NeckC2HolderJet hS.le α) (e : ∀ F : ForceBall γ b d, E F ≃L[ℝ] E₀) (_ : ∀ (F : ForceBall γ b d) (U : E F), r₀ (e F U) = (L F).change.jetCLM ha1.le hS.le (pos F).le (r F U))
        (_ : ‖r₀‖ ≤ 1) (T : ∀ F : ForceBall γ b d, E F →L[ℝ] HalfAngularSource (len F) α)
        (_ : ∀ F : ForceBall γ b d, IsHalfNeckOperator (pos F) (r F) (fun p => (halfWaist γ b d (residue b i) F * Real.cosh p.1.1) ^ 2) (X F) (T F)),
        Continuous fun F : ForceBall γ b d => ((L F).sourceEquiv ha1.le (Y := NeckHalfAngle) : HalfAngularSource (len F) α →L[ℝ] HalfAngularSource S₀ α).comp ((T F).comp ((e F).symm : E₀ →L[ℝ] E F)) := by
  filter_upwards [doubling_stretch_bounds γ b, doubling_half_neck_transported γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d str main
  intro i S₀ hS₀ hS len hlen X hX pos k L E _ _ E₀ _ _ r r₀ e he hr T hT
  obtain rfl : len = fun F : ForceBall γ b d => halfLength γ b d (residue b i) F := funext hlen
  obtain ⟨h2, str⟩ := str.2 i
  rw [← hS₀] at h2 str
  classical
  let X' : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient := fun F => if h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then X ⟨F, h⟩ else 0
  have eX (F : ForceBall γ b d) : X' F = X F := dif_pos F.2
  exact main (residue b i) S₀ h2 hS str X' (fun F hF => (eX ⟨F, hF⟩).symm ▸ hX ⟨F, hF⟩) pos k L r r₀ e he hr T fun F => (eX F).symm ▸ hT F

theorem doubling_full_end_family (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : Fin γ) (S₀ : ℝ) (_ : S₀ = fullLength γ b d (residue γ i) 0) (hS : 0 < S₀) (len : ForceBall γ b d → ℝ) (_ : ∀ F, len F = fullLength γ b d (residue γ i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsFullNeckChart (γ := γ) (b := b) χ ψ α K d (residue γ i) F (X F)) (pos : ∀ F : ForceBall γ b d, 0 < len F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
        {E : ForceBall γ b d → Type*} [∀ F : ForceBall γ b d, NormedAddCommGroup (E F)] [∀ F : ForceBall γ b d, NormedSpace ℝ (E F)] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
        (r : ∀ F : ForceBall γ b d, E F →L[ℝ] ↥(NeckC2HolderJet (pos F).le α)) (r₀ : E₀ →L[ℝ] NeckC2HolderJet hS.le α) (e : ∀ F : ForceBall γ b d, E F ≃L[ℝ] E₀) (_ : ∀ (F : ForceBall γ b d) (U : E F), r₀ (e F U) = (L F).change.jetCLM ha1.le hS.le (pos F).le (r F U))
        (_ : ‖r₀‖ ≤ 1) (right : Bool) (T : ∀ F : ForceBall γ b d, E F →L[ℝ] CircleC1Jet α)
        (_ : ∀ F : ForceBall γ b d, IsNeckTrace (pos F) (r F) (cylinderEndpoint (pos F) right) (fullEndFactor γ b d (residue γ i) F) (X F) (T F)), Continuous fun F : ForceBall γ b d => (T F).comp ((e F).symm : E₀ →L[ℝ] E F) := by
  filter_upwards [doubling_stretch_bounds γ b, doubling_full_end_transported γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d str main
  intro i S₀ hS₀ hS len hlen X hX pos k L E _ _ E₀ _ _ r r₀ e he hr right T hT
  obtain rfl : len = fun F : ForceBall γ b d => fullLength γ b d (residue γ i) F := funext hlen
  obtain ⟨h2, str⟩ := str.1 i
  rw [← hS₀] at h2 str
  classical
  let X' : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient := fun F => if h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then X ⟨F, h⟩ else 0
  have eX (F : ForceBall γ b d) : X' F = X F := dif_pos F.2
  exact main (residue γ i) S₀ h2 hS str X' (fun F hF => (eX ⟨F, hF⟩).symm ▸ hX ⟨F, hF⟩) pos k L r r₀ e he hr right T fun F => (eX F).symm ▸ hT F

theorem doubling_half_end_family (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : Fin b) (S₀ : ℝ) (_ : S₀ = halfLength γ b d (residue b i) 0) (hS : 0 < S₀) (len : ForceBall γ b d → ℝ) (_ : ∀ F, len F = halfLength γ b d (residue b i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsHalfNeckChart (γ := γ) (b := b) χ ψ α K' d (residue b i) F (X F)) (pos : ∀ F : ForceBall γ b d, 0 < len F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
        {E : ForceBall γ b d → Type*} [∀ F : ForceBall γ b d, NormedAddCommGroup (E F)] [∀ F : ForceBall γ b d, NormedSpace ℝ (E F)] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
        (r : ∀ F : ForceBall γ b d, E F →L[ℝ] ↥(NeckC2HolderJet (pos F).le α)) (r₀ : E₀ →L[ℝ] NeckC2HolderJet hS.le α) (e : ∀ F : ForceBall γ b d, E F ≃L[ℝ] E₀) (_ : ∀ (F : ForceBall γ b d) (U : E F), r₀ (e F U) = (L F).change.jetCLM ha1.le hS.le (pos F).le (r F U))
        (right : Bool) {PV : E₀ →ₗ[ℝ] HalfNeumannC2Jet α} {QV : E₀ →ₗ[ℝ] HalfNeumannC1Jet α} (_ : HalfTraceMaps hS r₀ (cylinderEndpoint hS right) PV QV)
        (T : ∀ F : ForceBall γ b d, E F →L[ℝ] HalfNeumannC1Jet α)
        (_ : ∀ F : ForceBall γ b d, IsHalfNeckTrace (pos F) (r F) (cylinderEndpoint (pos F) right) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (X F) (T F)), Continuous fun F : ForceBall γ b d => (T F).comp ((e F).symm : E₀ →L[ℝ] E F) := by
  filter_upwards [doubling_stretch_bounds γ b, doubling_half_end_transported γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d str main
  intro i S₀ hS₀ hS len hlen X hX pos k L E _ _ E₀ _ _ r r₀ e he right PV QV maps T hT
  obtain rfl : len = fun F : ForceBall γ b d => halfLength γ b d (residue b i) F := funext hlen
  obtain ⟨h2, str⟩ := str.2 i
  rw [← hS₀] at h2 str
  classical
  let X' : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient := fun F => if h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then X ⟨F, h⟩ else 0
  have eX (F : ForceBall γ b d) : X' F = X F := dif_pos F.2
  exact main (residue b i) S₀ h2 hS str X' (fun F hF => (eX ⟨F, hF⟩).symm ▸ hX ⟨F, hF⟩) pos k L r r₀ e he right maps T fun F => (eX F).symm ▸ hT F

/-- **The charts `G` of a glued surface have the necks of the doubling for the force `F`**, of half lengths `SF`, `SH`. -/
structure IsDoublingNecks {γ b : ℕ} [NeZero γ] [NeZero b] (χ ψ : ℝ → ℝ) (α K K' d : ℝ) (F : IndependentDoublingForces γ b) (SF : Fin γ → ℝ) (SH : Fin b → ℝ) {I : Type} {T : I → ReferenceSheet} (G : SurfaceCharts (Fin γ) (Fin b) I T) : Prop where
  chartF : ∀ e, IsFullNeckChart χ ψ α K d (residue γ e) F (G.placedF e)
  chartH : ∀ e, IsHalfNeckChart χ ψ α K' d (residue b e) F (G.placedH e)
  waistF : ∀ e, G.aF e = fullWaist γ b d (residue γ e) F
  waistH : ∀ e, G.aH e = halfWaist γ b d (residue b e) F
  factorF : ∀ e, G.aF e * Real.cosh (SF e) * articleAuxiliaryRadialOmegaAmbient (G.pF e + G.qF e (bridgeCentre false)) = fullEndFactor γ b d (residue γ e) F
  factorH : ∀ e, G.aH e * Real.cosh (SH e) * articleAuxiliaryRadialOmegaAmbient (0 + G.qH e (bridgeCentre true)) = 5 / 2 * Real.sqrt (referenceWaist γ b d)

theorem bridgeCentre_factor (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : articleAuxiliaryRadialOmegaAmbient (0 + Q (bridgeCentre true)) = 1 := by
  have n1 : ‖bridgeCentre true‖ = 1 := by simp [bridgeCentre, sphereChartXAxis]
  rw [articleAuxiliaryRadialOmegaAmbient, zero_add, Q.norm_map, n1]
  simp [articleAuxiliaryRadialOmegaProfile]

/-- **The charts of `matched_operator` have the necks of the doubling.** -/
theorem matchedCharts_isDoublingNecks (γ b : ℕ) [NeZero γ] [NeZero b] (χ ψ : ℝ → ℝ) (α Kf Kh : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      (∀ e, 0 < q.len (.inl e)) → (∀ e, 0 < q.len (.inr e)) →
      ∀ {r₃ : ℝ} (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
      (∀ i, fullMatchedData A τ d α Kf i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α Kh j (P j) (v j)) → ∀ ZF ZH κ G,
        IsDoublingNecks χ ψ α Kf Kh d F (fun e => q.len (.inl e)) (fun e => q.len (.inr e)) (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G) := by
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  filter_upwards [win, reference_weights γ b, waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) (show (0 : ℝ) < 5 / 4 by norm_num)] with d win wts small
  intro hd hd1 hc hc1 F hF z hz A τ q pF pH r₃ h a B gap P v dataF dataH ZF ZH κ G
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hq10 : Real.sqrt τ ≤ 5 / 4 := small _ (win F hF z hz).1
  have q0 := Real.sqrt_nonneg τ
  have L := referenceLift_isLift γ b hz
  obtain ⟨wF, wH⟩ := wts F hF z hz
  have hcoshF (j : Fin γ) : τ * A.fullWeight (residue γ j) * Real.cosh (q.len (.inl j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inl j) = _ := normalizedData_len hd F z hz (.inl j)
    rw [e]
    have w := wF (residue γ j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, hq10, q0])
  have hcoshH (j : Fin b) : τ * A.boundaryWeight (residue b j) * Real.cosh (q.len (.inr j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inr j) = _ := normalizedData_len hd F z hz (.inr j)
    rw [e]
    have w := wH (residue b j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, hq10, q0])
  refine ⟨fun e => ⟨z, hz, hc, hc1, h, _, _, _, dataF _, pF e, hcoshF e, ?_⟩, fun e => ⟨z, hz, r₃, a, _, _, _, dataH _, pH e, hcoshH e, ?_⟩, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · funext x; exact (fullPlace_apply _ _ _ _).symm
  · funext x; exact zero_add _
  · exact congrArg (τ * ·) (congrFun L.fullWeight _)
  · exact congrArg (τ * ·) (congrFun L.boundaryWeight _)
  · refine congrArg₂ (· * ·) (hcoshF e) ?_
    exact congrArg articleAuxiliaryRadialOmegaAmbient ((fullPlace_apply _ _ _ _).symm.trans (fullPlaceLift_eq hc hc1 L (residue γ e) _))
  · exact (congrArg₂ (· * ·) (hcoshH e) (bridgeCentre_factor _)).trans (mul_one _)

section Conjugation
variable {S₀ S : ℝ} {h k : ℝ → ℝ} (L : NeckLink S₀ S h k) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hS₀ : 0 < S₀) (hS : 0 < S)

/-- The operator of a half neck, conjugated by the change of the length. -/
def halfConj (T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] HalfAngularSource S α) : ArticleBrokenHalfNeckHeight hS₀.le α →L[ℝ] HalfAngularSource S₀ α :=
  ((L.sourceEquiv hα1 (Y := NeckHalfAngle)).toContinuousLinearMap).comp (T.comp (L.halfJetEquiv hα1 hS₀ hS).symm.toContinuousLinearMap)

/-- The conormal at an end of a full neck as an operator on the heights of the neck of half length `S₀`. -/
def fullEndConj (T : NeckC2HolderJet hS.le α →L[ℝ] CircleC1Jet α) : NeckC2HolderJet hS₀.le α →L[ℝ] CircleC1Jet α := T.comp (L.jetEquiv hα1 hS₀ hS).symm.toContinuousLinearMap

/-- The conormal at an end of a half neck as an operator on the heights of the neck of half length `S₀`. -/
def halfEndConj (T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] HalfNeumannC1Jet α) : ArticleBrokenHalfNeckHeight hS₀.le α →L[ℝ] HalfNeumannC1Jet α := T.comp (L.halfJetEquiv hα1 hS₀ hS).symm.toContinuousLinearMap
end Conjugation

theorem doubling_half_neck_invariant (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : Fin b) (S₀ : ℝ) (_ : S₀ = halfLength γ b d (residue b i) 0) (hS : 0 < S₀) (len : ForceBall γ b d → ℝ) (_ : ∀ F, len F = halfLength γ b d (residue b i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsHalfNeckChart (γ := γ) (b := b) χ ψ α K' d (residue b i) F (X F)) (pos : ∀ F : ForceBall γ b d, 0 < len F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
        (T : ∀ F : ForceBall γ b d, ArticleBrokenHalfNeckHeight (pos F).le α →L[ℝ] HalfAngularSource (len F) α)
        (_ : ∀ F : ForceBall γ b d, IsHalfNeckOperator (pos F) (neckAngularInvariantJetSubmodule (pos F).le α).subtypeL (fun p => (halfWaist γ b d (residue b i) F * Real.cosh p.1.1) ^ 2) (X F) (T F)),
        Continuous fun F : ForceBall γ b d => halfConj (L F) ha1.le hS (pos F) (T F) := by
  filter_upwards [doubling_half_neck_family γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro i S₀ hS₀ hS len hlen X hX pos k L T hT
  exact main i S₀ hS₀ hS len hlen X hX pos k L (E := fun F => ↥(neckAngularInvariantJetSubmodule (pos F).le α)) (fun F => (neckAngularInvariantJetSubmodule (pos F).le α).subtypeL) (neckAngularInvariantJetSubmodule hS.le α).subtypeL (fun F => (L F).halfJetEquiv ha1.le hS (pos F)) (fun F U => rfl) (Submodule.norm_subtypeL_le _) T hT

theorem doubling_full_end_invariant (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : Fin γ) (S₀ : ℝ) (_ : S₀ = fullLength γ b d (residue γ i) 0) (hS : 0 < S₀) (len : ForceBall γ b d → ℝ) (_ : ∀ F, len F = fullLength γ b d (residue γ i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsFullNeckChart (γ := γ) (b := b) χ ψ α K d (residue γ i) F (X F)) (pos : ∀ F : ForceBall γ b d, 0 < len F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
        (right : Bool) (T : ∀ F : ForceBall γ b d, NeckC2HolderJet (pos F).le α →L[ℝ] CircleC1Jet α)
        (_ : ∀ F : ForceBall γ b d, IsNeckTrace (pos F) (ContinuousLinearMap.id ℝ _) (cylinderEndpoint (pos F) right) (fullEndFactor γ b d (residue γ i) F) (X F) (T F)),
        Continuous fun F : ForceBall γ b d => fullEndConj (L F) ha1.le hS (pos F) (T F) := by
  filter_upwards [doubling_full_end_family γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro i S₀ hS₀ hS len hlen X hX pos k L right T hT
  exact main i S₀ hS₀ hS len hlen X hX pos k L (E := fun F => ↥(NeckC2HolderJet (pos F).le α)) (fun F => ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) (fun F => (L F).jetEquiv ha1.le hS (pos F)) (fun F U => rfl) ContinuousLinearMap.norm_id_le right T hT

theorem doubling_half_end_invariant (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (i : Fin b) (S₀ : ℝ) (_ : S₀ = halfLength γ b d (residue b i) 0) (hS : 0 < S₀) (len : ForceBall γ b d → ℝ) (_ : ∀ F, len F = halfLength γ b d (residue b i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsHalfNeckChart (γ := γ) (b := b) χ ψ α K' d (residue b i) F (X F)) (pos : ∀ F : ForceBall γ b d, 0 < len F) (k : ForceBall γ b d → ℝ → ℝ)
        (L : ∀ F : ForceBall γ b d, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
        (right : Bool) (T : ∀ F : ForceBall γ b d, ArticleBrokenHalfNeckHeight (pos F).le α →L[ℝ] HalfNeumannC1Jet α)
        (_ : ∀ F : ForceBall γ b d, IsHalfNeckTrace (pos F) (neckAngularInvariantJetSubmodule (pos F).le α).subtypeL (cylinderEndpoint (pos F) right) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (X F) (T F)),
        Continuous fun F : ForceBall γ b d => halfEndConj (L F) ha1.le hS (pos F) (T F) := by
  filter_upwards [doubling_half_end_family γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro i S₀ hS₀ hS len hlen X hX pos k L right T hT
  exact main i S₀ hS₀ hS len hlen X hX pos k L (E := fun F => ↥(neckAngularInvariantJetSubmodule (pos F).le α)) (fun F => (neckAngularInvariantJetSubmodule (pos F).le α).subtypeL) (neckAngularInvariantJetSubmodule hS.le α).subtypeL (fun F => (L F).halfJetEquiv ha1.le hS (pos F)) (fun F U => rfl) right (half_trace_maps hS _) T hT

theorem doubling_glued_full_operators (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (SF₀ : Fin γ → ℝ) (SH₀ : Fin b → ℝ) (_ : ∀ e, SF₀ e = fullLength γ b d (residue γ e) 0) (_ : ∀ e, SH₀ e = halfLength γ b d (residue b e) 0)
      (SF : ForceBall γ b d → Fin γ → ℝ) (SH : ForceBall γ b d → Fin b → ℝ) (_ : ∀ F e, SF F e = fullLength γ b d (residue γ e) F) (_ : ∀ F e, SH F e = halfLength γ b d (residue b e) F)
      (pF₀ : ∀ e, 0 < SF₀ e) (pH₀ : ∀ e, 0 < SH₀ e) (hF : ∀ F e, neckDNThreshold ≤ SF F e) (hH : ∀ F e, neckDNThreshold ≤ SH F e)
      (kF : Fin γ → ForceBall γ b d → ℝ → ℝ) (kH : Fin b → ForceBall γ b d → ℝ → ℝ) (LF : ∀ e F, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (kF e F)) (LH : ∀ e F, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (kH e F))
      {I : Type} {T : ForceBall γ b d → I → ReferenceSheet} {R : ForceBall γ b d → ℝ} {hR : ∀ F, 0 < R F} {δ c0 : ℝ} {𝔯 : ∀ F i, FilledCylinder (filledDoublingA (T F i).d) → ℝ}
      {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (T F i).tF) (mixAngle (T F i).θF (T F i).θH) (sheetHole (R F) (T F i).tF), 0 ≤ 𝔯 F i p}
      (D : ∀ F, PieceDifferences (hF F) (hH F) (T F) (hR F) α δ c0 (𝔯 F) (h𝔯 F)) (G : ∀ F, SurfaceCharts (Fin γ) (Fin b) I (T F)) (_ : ∀ F, (D F).Reads ha1.le (G F))
      (_ : ∀ F : ForceBall γ b d, IsDoublingNecks χ ψ α K K' d F (SF F) (SH F) (G F)),
      ∀ e, Continuous fun F : ForceBall γ b d => neckConj (LF e F) ha1.le (pF₀ e) (neckDN_pos (hF F e)) (neckClosedC2JacobiCLM (neckDN_pos (hF F e)).le ha1.le + (D F).neckF e) := by
  filter_upwards [doubling_full_neck_family γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH I T R hR δ c0 𝔯 h𝔯 D G read necks e
  have hT (F : ForceBall γ b d) := (read F).neckF_operator e
  simp only [fun F => (necks F).waistF e] at hT
  exact main e (SF₀ e) (e1 e) (pF₀ e) (fun F => SF F e) (fun F => e3 F e) (fun F => (G F).placedF e) (fun F => (necks F).chartF e) (fun F => neckDN_pos (hF F e)) (kF e) (LF e) (fun F => (neckClosedC2JacobiCLM (neckDN_pos (hF F e)).le ha1.le + (D F).neckF e)) hT

theorem doubling_glued_half_operators (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (SF₀ : Fin γ → ℝ) (SH₀ : Fin b → ℝ) (_ : ∀ e, SF₀ e = fullLength γ b d (residue γ e) 0) (_ : ∀ e, SH₀ e = halfLength γ b d (residue b e) 0)
      (SF : ForceBall γ b d → Fin γ → ℝ) (SH : ForceBall γ b d → Fin b → ℝ) (_ : ∀ F e, SF F e = fullLength γ b d (residue γ e) F) (_ : ∀ F e, SH F e = halfLength γ b d (residue b e) F)
      (pF₀ : ∀ e, 0 < SF₀ e) (pH₀ : ∀ e, 0 < SH₀ e) (hF : ∀ F e, neckDNThreshold ≤ SF F e) (hH : ∀ F e, neckDNThreshold ≤ SH F e)
      (kF : Fin γ → ForceBall γ b d → ℝ → ℝ) (kH : Fin b → ForceBall γ b d → ℝ → ℝ) (LF : ∀ e F, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (kF e F)) (LH : ∀ e F, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (kH e F))
      {I : Type} {T : ForceBall γ b d → I → ReferenceSheet} {R : ForceBall γ b d → ℝ} {hR : ∀ F, 0 < R F} {δ c0 : ℝ} {𝔯 : ∀ F i, FilledCylinder (filledDoublingA (T F i).d) → ℝ}
      {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (T F i).tF) (mixAngle (T F i).θF (T F i).θH) (sheetHole (R F) (T F i).tF), 0 ≤ 𝔯 F i p}
      (D : ∀ F, PieceDifferences (hF F) (hH F) (T F) (hR F) α δ c0 (𝔯 F) (h𝔯 F)) (G : ∀ F, SurfaceCharts (Fin γ) (Fin b) I (T F)) (_ : ∀ F, (D F).Reads ha1.le (G F))
      (_ : ∀ F : ForceBall γ b d, IsDoublingNecks χ ψ α K K' d F (SF F) (SH F) (G F)),
      ∀ e, Continuous fun F : ForceBall γ b d => halfConj (LH e F) ha1.le (pH₀ e) (neckDN_pos (hH F e)) (articleBrokenHalfNeckJacobiCLM (SH F e) (neckDN_pos (hH F e)) α ha1.le + (D F).neckH e) := by
  filter_upwards [doubling_half_neck_invariant γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH I T R hR δ c0 𝔯 h𝔯 D G read necks e
  have hT (F : ForceBall γ b d) := (read F).neckH_operator e
  simp only [fun F => (necks F).waistH e] at hT
  exact main e (SH₀ e) (e2 e) (pH₀ e) (fun F => SH F e) (fun F => e4 F e) (fun F => (G F).placedH e) (fun F => (necks F).chartH e) (fun F => neckDN_pos (hH F e)) (kH e) (LH e) (fun F => (articleBrokenHalfNeckJacobiCLM (SH F e) (neckDN_pos (hH F e)) α ha1.le + (D F).neckH e)) hT

theorem doubling_glued_full_ends (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (SF₀ : Fin γ → ℝ) (SH₀ : Fin b → ℝ) (_ : ∀ e, SF₀ e = fullLength γ b d (residue γ e) 0) (_ : ∀ e, SH₀ e = halfLength γ b d (residue b e) 0)
      (SF : ForceBall γ b d → Fin γ → ℝ) (SH : ForceBall γ b d → Fin b → ℝ) (_ : ∀ F e, SF F e = fullLength γ b d (residue γ e) F) (_ : ∀ F e, SH F e = halfLength γ b d (residue b e) F)
      (pF₀ : ∀ e, 0 < SF₀ e) (pH₀ : ∀ e, 0 < SH₀ e) (hF : ∀ F e, neckDNThreshold ≤ SF F e) (hH : ∀ F e, neckDNThreshold ≤ SH F e)
      (kF : Fin γ → ForceBall γ b d → ℝ → ℝ) (kH : Fin b → ForceBall γ b d → ℝ → ℝ) (LF : ∀ e F, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (kF e F)) (LH : ∀ e F, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (kH e F))
      {I : Type} {T : ForceBall γ b d → I → ReferenceSheet} {R : ForceBall γ b d → ℝ} {hR : ∀ F, 0 < R F} {δ c0 : ℝ} {𝔯 : ∀ F i, FilledCylinder (filledDoublingA (T F i).d) → ℝ}
      {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (T F i).tF) (mixAngle (T F i).θF (T F i).θH) (sheetHole (R F) (T F i).tF), 0 ≤ 𝔯 F i p}
      (D : ∀ F, PieceDifferences (hF F) (hH F) (T F) (hR F) α δ c0 (𝔯 F) (h𝔯 F)) (G : ∀ F, SurfaceCharts (Fin γ) (Fin b) I (T F)) (_ : ∀ F, (D F).Reads ha1.le (G F))
      (_ : ∀ F : ForceBall γ b d, IsDoublingNecks χ ψ α K K' d F (SF F) (SH F) (G F)),
      ∀ e r, Continuous fun F : ForceBall γ b d => fullEndConj (LF e F) ha1.le (pF₀ e) (neckDN_pos (hF F e)) (neckC2RadialTraceCLM (neckDN_pos (hF F e)).le α (cylinderEndpoint (neckDN_pos (hF F e)) r) + (D F).endF e r) := by
  filter_upwards [doubling_full_end_invariant γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH I T R hR δ c0 𝔯 h𝔯 D G read necks e r
  have hT (F : ForceBall γ b d) := (read F).endF_trace e r
  simp only [cylinderEndpoint_cosh] at hT
  simp only [fun F => (necks F).factorF e] at hT
  exact main e (SF₀ e) (e1 e) (pF₀ e) (fun F => SF F e) (fun F => e3 F e) (fun F => (G F).placedF e) (fun F => (necks F).chartF e) (fun F => neckDN_pos (hF F e)) (kF e) (LF e) r (fun F => (neckC2RadialTraceCLM (neckDN_pos (hF F e)).le α (cylinderEndpoint (neckDN_pos (hF F e)) r) + (D F).endF e r)) hT

theorem doubling_glued_half_ends (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (SF₀ : Fin γ → ℝ) (SH₀ : Fin b → ℝ) (_ : ∀ e, SF₀ e = fullLength γ b d (residue γ e) 0) (_ : ∀ e, SH₀ e = halfLength γ b d (residue b e) 0)
      (SF : ForceBall γ b d → Fin γ → ℝ) (SH : ForceBall γ b d → Fin b → ℝ) (_ : ∀ F e, SF F e = fullLength γ b d (residue γ e) F) (_ : ∀ F e, SH F e = halfLength γ b d (residue b e) F)
      (pF₀ : ∀ e, 0 < SF₀ e) (pH₀ : ∀ e, 0 < SH₀ e) (hF : ∀ F e, neckDNThreshold ≤ SF F e) (hH : ∀ F e, neckDNThreshold ≤ SH F e)
      (kF : Fin γ → ForceBall γ b d → ℝ → ℝ) (kH : Fin b → ForceBall γ b d → ℝ → ℝ) (LF : ∀ e F, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (kF e F)) (LH : ∀ e F, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (kH e F))
      {I : Type} {T : ForceBall γ b d → I → ReferenceSheet} {R : ForceBall γ b d → ℝ} {hR : ∀ F, 0 < R F} {δ c0 : ℝ} {𝔯 : ∀ F i, FilledCylinder (filledDoublingA (T F i).d) → ℝ}
      {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (T F i).tF) (mixAngle (T F i).θF (T F i).θH) (sheetHole (R F) (T F i).tF), 0 ≤ 𝔯 F i p}
      (D : ∀ F, PieceDifferences (hF F) (hH F) (T F) (hR F) α δ c0 (𝔯 F) (h𝔯 F)) (G : ∀ F, SurfaceCharts (Fin γ) (Fin b) I (T F)) (_ : ∀ F, (D F).Reads ha1.le (G F))
      (_ : ∀ F : ForceBall γ b d, IsDoublingNecks χ ψ α K K' d F (SF F) (SH F) (G F)),
      ∀ e r, Continuous fun F : ForceBall γ b d => halfEndConj (LH e F) ha1.le (pH₀ e) (neckDN_pos (hH F e)) (neckHalfC1RadialTraceCLM (neckDN_pos (hH F e)).le α (cylinderEndpoint (neckDN_pos (hH F e)) r) + (D F).endH e r) := by
  filter_upwards [doubling_half_end_invariant γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d main
  intro SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH I T R hR δ c0 𝔯 h𝔯 D G read necks e r
  have hT (F : ForceBall γ b d) := (read F).endH_trace e r
  simp only [cylinderEndpoint_cosh] at hT
  simp only [fun F => (necks F).factorH e] at hT
  exact main e (SH₀ e) (e2 e) (pH₀ e) (fun F => SH F e) (fun F => e4 F e) (fun F => (G F).placedH e) (fun F => (necks F).chartH e) (fun F => neckDN_pos (hH F e)) (kH e) (LH e) r (fun F => (neckHalfC1RadialTraceCLM (neckDN_pos (hH F e)).le α (cylinderEndpoint (neckDN_pos (hH F e)) r) + (D F).endH e r)) hT

/-- **lem:continuity for the necks of the doubling with `γ, b ≥ 1`.** For every force `F` with `‖F‖ ≤ d²` let `D F` be the differences of a glued surface with the necks of the doubling for the force `F`. The operators of the necks and the conormals at their
ends, moved to the spaces for the force `0` by the isomorphisms of `neckStretch` (those of `HasBrokenIsomorphisms`), are continuous in `F` in the operator norm. The sheets of the surfaces are arbitrary here. -/
theorem doubling_glued_necks_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < (α : ℝ)) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ (SF₀ : Fin γ → ℝ) (SH₀ : Fin b → ℝ) (_ : ∀ e, SF₀ e = fullLength γ b d (residue γ e) 0) (_ : ∀ e, SH₀ e = halfLength γ b d (residue b e) 0)
      (SF : ForceBall γ b d → Fin γ → ℝ) (SH : ForceBall γ b d → Fin b → ℝ) (_ : ∀ F e, SF F e = fullLength γ b d (residue γ e) F) (_ : ∀ F e, SH F e = halfLength γ b d (residue b e) F)
      (pF₀ : ∀ e, 0 < SF₀ e) (pH₀ : ∀ e, 0 < SH₀ e) (hF : ∀ F e, neckDNThreshold ≤ SF F e) (hH : ∀ F e, neckDNThreshold ≤ SH F e)
      (kF : Fin γ → ForceBall γ b d → ℝ → ℝ) (kH : Fin b → ForceBall γ b d → ℝ → ℝ) (LF : ∀ e F, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (kF e F)) (LH : ∀ e F, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (kH e F))
      {I : Type} {T : ForceBall γ b d → I → ReferenceSheet} {R : ForceBall γ b d → ℝ} {hR : ∀ F, 0 < R F} {δ c0 : ℝ} {𝔯 : ∀ F i, FilledCylinder (filledDoublingA (T F i).d) → ℝ}
      {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (T F i).tF) (mixAngle (T F i).θF (T F i).θH) (sheetHole (R F) (T F i).tF), 0 ≤ 𝔯 F i p}
      (D : ∀ F, PieceDifferences (hF F) (hH F) (T F) (hR F) α δ c0 (𝔯 F) (h𝔯 F)) (G : ∀ F, SurfaceCharts (Fin γ) (Fin b) I (T F)) (_ : ∀ F, (D F).Reads ha1.le (G F))
      (_ : ∀ F : ForceBall γ b d, IsDoublingNecks χ ψ α K K' d F (SF F) (SH F) (G F)),
      (∀ e, Continuous fun F : ForceBall γ b d => neckConj (LF e F) ha1.le (pF₀ e) (neckDN_pos (hF F e)) (neckClosedC2JacobiCLM (neckDN_pos (hF F e)).le ha1.le + (D F).neckF e)) ∧
      (∀ e, Continuous fun F : ForceBall γ b d => halfConj (LH e F) ha1.le (pH₀ e) (neckDN_pos (hH F e)) (articleBrokenHalfNeckJacobiCLM (SH F e) (neckDN_pos (hH F e)) α ha1.le + (D F).neckH e)) ∧
      (∀ e r, Continuous fun F : ForceBall γ b d => fullEndConj (LF e F) ha1.le (pF₀ e) (neckDN_pos (hF F e)) (neckC2RadialTraceCLM (neckDN_pos (hF F e)).le α (cylinderEndpoint (neckDN_pos (hF F e)) r) + (D F).endF e r)) ∧
      ∀ e r, Continuous fun F : ForceBall γ b d => halfEndConj (LH e F) ha1.le (pH₀ e) (neckDN_pos (hH F e)) (neckHalfC1RadialTraceCLM (neckDN_pos (hH F e)).le α (cylinderEndpoint (neckDN_pos (hH F e)) r) + (D F).endH e r) := by
  filter_upwards [doubling_glued_full_operators γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K', doubling_glued_half_operators γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K', doubling_glued_full_ends γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K', doubling_glued_half_ends γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'] with d m1 m2 m3 m4
  intro SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH I T R hR δ c0 𝔯 h𝔯 D G read necks
  exact ⟨m1 SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH D G read necks, m2 SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH D G read necks, m3 SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH D G read necks, m4 SF₀ SH₀ e1 e2 SF SH e3 e4 pF₀ pH₀ hF hH kF kH LF LH D G read necks⟩


end Steklov.Realization.Analytic
