module

public import SteklovLean.Realization.Analytic.ReferenceOperatorPolynomial

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **thm:reference as an isomorphism**, from `HasReferenceInverse`, the conclusion of `reference_theorem`, `stacking_reference_theorem` and
`doubling_reference_theorem`. The restriction to invariant subspaces is `invariantRestrictionEquiv` in InvariantInverse.lean. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_73150fc4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The conclusion of thm:reference in the norms of def:broken: `𝒜₀` is a continuous linear equivalence for every family of scale functions with
constants polynomial in `X`, with norm at most `C(χ) + A X^N + 7` and inverse of norm at most `b`. -/
def HasReferenceOperator (χ : ForceProfileCutoff) {α : ℝ≥0} (hα1 : (α : ℝ) < 1) (δ C K1 Λ0 c0 : ℝ) (N0 : ℕ) (A : ℝ) (N : ℕ) (Kκ : ℝ) {EF EH I : Type}
    [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (P : I → ReferenceSheetData) {R : ℝ} (hR : 0 < R)
    (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (eF : EF × Bool ≃ Σ i, Fin (P i).γ) (eH : EH × Bool ≃ Σ i, Fin (P i).β)
    (b : ℝ) : Prop :=
      ∃ (κ : ∀ i, Fin (P i).γ ⊕ Fin (P i).β → ℝ) (G : ∀ i, (Fin (P i).γ ⊕ Fin (P i).β → ℝ) ≃L[ℝ] (Fin (P i).γ ⊕ Fin (P i).β → ℝ)),
        (∀ i v, G i v = (P i).matrix.mulVec v) ∧
        (∀ i, SheetHeightRadii (sheetTau (P i).tF) (mixAngle (P i).θF (P i).θH) (sheetHole R (P i).tF) (κ i) Kκ) ∧
        ∀ (𝔯 : ∀ i, FilledCylinder (filledDoublingA (P i).d) → ℝ)
          (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (P i).tF) (mixAngle (P i).θF (P i).θH) (sheetHole R (P i).tF), 0 ≤ 𝔯 i p) {X : ℝ}
          {K r1 : I → ℝ}, IsReferenceScaleFamily (fun i => (P i).toSheet (κ i) (G i)) R C Λ0 K1 X N0 K r1 𝔯 → 0 ≤ X →
          ∃ e : BrokenHeights hF hH (fun i => (P i).toSheet (κ i) (G i)) hR α δ ≃L[ℝ]
              BrokenData (fun i => (P i).toSheet (κ i) (G i)) hR α δ c0 𝔯 h𝔯 SF SH,
            (∀ x y, IsBrokenImage hF hH (fun i => (P i).toSheet (κ i) (G i)) hR δ c0 𝔯 h𝔯 χ hα1.le eF eH x y ↔ e x = y) ∧
            (∀ x, ‖e x‖ ≤ (neckOperatorConstant χ + A * X ^ N + 7) * ‖x‖) ∧ ∀ y, ‖e.symm y‖ ≤ b * ‖y‖

/-- **thm:reference: `𝒜₀` is an isomorphism**, with `‖𝒜₀‖ ≤ C(χ) + A X^N + 7` and `‖𝒜₀⁻¹‖ ≤ b`, where `b` is the bound of `HasReferenceInverse`.
The numbers `A`, `N` depend only on the fixed constants of the norms and of the scale functions. -/
theorem exists_reference_operator {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (χ : ForceProfileCutoff) {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ}
      (P : I → ReferenceSheetData) {R B b : ℝ} {n : ℕ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
      {eF : EF × Bool ≃ Σ i, Fin (P i).γ} {eH : EH × Bool ≃ Σ i, Fin (P i).β} (hR : 0 < R), 0 ≤ b →
      (∀ i j, filledDoublingA (P i).d + 1 ≤ ((P i).tF j).val) → (∀ i j, ((P i).tF j).val + 1 < filledDoublingT (P i).d + 12) →
      4 * R * (B * (1 + |Real.log R|) ^ n) ≤ 1 → HasReferenceInverse χ α δ B C K1 Λ0 c0 n N0 P R hF hH eF eH b →
      HasReferenceOperator χ hα1 δ C K1 Λ0 c0 N0 A N (B * (1 + |Real.log R|) ^ n) P hR hF hH eF eH b := by
  refine (exists_reference_operator_of_solvable hα hα1 N0 hδ hδ1 hC hΛ0 hc0 hK1).elim fun A h => h.elim fun N h => ⟨A, N, h.1, ?_⟩
  intro χ EF EH I _ _ _ SF SH P R B b n hF hH eF eH hR hb hfar htop hsmall hinv
  refine hinv.elim fun κ k => k.elim fun G k => ⟨κ, G, k.1, k.2.1, ?_⟩
  exact h.2 χ (fun i => (P i).toSheet (κ i) (G i)) hR hb hfar htop hsmall k.2.1 k.2.2


end Steklov.Realization.Analytic
