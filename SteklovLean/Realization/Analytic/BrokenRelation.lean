module

public import SteklovLean.Realization.Analytic.NeckOperatorRelation
public import SteklovLean.Realization.Analytic.ReferenceInverse
public import SteklovLean.Realization.Analytic.SheetOperatorRelation

@[expose] public section

/-! **The reference operator `𝒜₀` of def:broken as a relation** between the broken height space (necks, source coefficients, sheets) and the
data (sources, gauges, value jumps, derivative jumps). It is linear, and it is the reference problem of thm:reference. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_0ab03750_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The sheets with a common `R`, `α`, `δ`, `c₀`. -/
abbrev sheetOperatorData {I : Type} (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
    (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) (i : I) :
    SheetOperatorData := ⟨⟨T i, R, hR, α, δ⟩, c0, 𝔯 i, h𝔯 i⟩

section broken
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)

/-- **The broken height space** with the source coefficients. -/
abbrev BrokenHeights : Type := NeckHeights hF hH α × ∀ i, (SheetHeightData.mk (T i) R hR α δ).Space
/-- **The data**: sources and gauges of the necks, sources of the sheets, value jumps and derivative jumps. -/
abbrev BrokenData (SF : EF → ℝ) (SH : EH → ℝ) : Type := NeckData SF SH α × (∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space) ×
  (∀ j, MixV (EF × Bool) (EH × Bool) α j) × (∀ j, MixT (EF × Bool) (EH × Bool) α j)

variable {α} (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)

/-- **The relation `𝒜₀ (u, z) = (q, j₀, j₁, g)`**: `ℒ_cat u - Ψ z` and the gauges on the necks, `𝔯² J u` on the sheets; the values of the sheet
are the values of the neck minus `j₀`, and `j₁` is the sum of the outgoing derivatives of neck and sheet. -/
structure IsBrokenImage (x : BrokenHeights hF hH T hR α δ) (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) : Prop where
  neck : neckOperator hF hH χ hα1 x.1 = y.1
  sheet : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsImage (x.2 i) (y.2.1 i) (sheetV eF eH i ((fun j => neckValueAt hF hH j x.1) - y.2.2.1))
    (sheetT eF eH i (y.2.2.2 - fun j => neckNormalAt hF hH j x.1))

variable {hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}

/-- **The relation is the reference problem of thm:reference.** -/
theorem IsBrokenImage.isReferenceSolution (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i))
    {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) :
    IsReferenceSolution χ hF hH T R eF eH y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2
      (fun i => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i))) y.2.2.1 y.2.2.2 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
      (fun i => (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).toFun (x.2 i)) (fun j => neckValueAt hF hH j x.1) (fun j => neckNormalAt hF hH j x.1) :=
  ⟨(isNeckFamilyInhomogeneous_iff hF hH χ hα1).mpr ⟨hx.neck, rfl, rfl⟩, fun i => (hx.sheet i).isSourceField (h i), fun i => (hx.sheet i).traces⟩

/-- A solution of the reference problem with finite sheet norms gives an element of the broken height space. -/
theorem exists_isBrokenImage (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i))
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} {x : NeckHeights hF hH α} {u : I → ℝ × ℝ → ℝ} {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j}
    {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j} (hx : IsReferenceSolution χ hF hH T R eF eH y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2
      (fun i => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i))) y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 u v t)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i, (SheetHeightData.mk (T i) R hR α δ).Bound (u i) M) :
    ∃ w : ∀ i, (SheetHeightData.mk (T i) R hR α δ).Space, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH (x, w) y ∧ ∀ i, ‖w i‖ ≤ M := by
  obtain ⟨h1, rfl, rfl⟩ := (isNeckFamilyInhomogeneous_iff hF hH χ hα1).mp hx.necks
  choose w w1 w2 w3 using fun i => SheetOperatorData.exists_height (h i) (hx.fields i) (hx.traces i) hM (hu i)
  exact ⟨w, ⟨h1, w1⟩, w2⟩

theorem sheetV_ext {v v' : ∀ j, MixV (EF × Bool) (EH × Bool) α j} (h : ∀ i, sheetV eF eH i v = sheetV eF eH i v') : v = v' := by
  funext j
  match j with
  | .inl p =>
    have h1 : v (.inl (eF.symm (eF p))) = v' (.inl (eF.symm (eF p))) := congrFun (h (eF p).1) (.inl (eF p).2)
    rwa [eF.symm_apply_apply] at h1
  | .inr p =>
    have h1 : v (.inr (eH.symm (eH p))) = v' (.inr (eH.symm (eH p))) := congrFun (h (eH p).1) (.inr (eH p).2)
    rwa [eH.symm_apply_apply] at h1
end broken
end Steklov.Realization.Analytic
