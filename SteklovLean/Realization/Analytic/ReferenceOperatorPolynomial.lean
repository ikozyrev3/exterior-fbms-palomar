module

public import SteklovLean.Realization.Analytic.ReferenceOperator

@[expose] public section

/-! **thm:reference in the norms of def:broken with polynomial bounds.** `HasReferenceInverse` is the conclusion of `reference_theorem`, of
`stacking_reference_theorem` and of `doubling_reference_theorem`. Here it is turned into an isomorphism of the broken height space with the data,
for every scale function `𝔯` of def:pregluing. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_bdae5bea_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The scale functions on the sheets, with constants `K i`, `1/r1 i` polynomial in `X ≥ 1/|d i|` and `K i` polynomial in `1 + |log R|`. -/
structure IsReferenceScaleFamily {I : Type} (T : I → ReferenceSheet) (R C Λ0 K1 X : ℝ) (N0 : ℕ) (K r1 : I → ℝ)
    (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ) : Prop where
  one_le_K : ∀ i, 1 ≤ K i
  r1_pos : ∀ i, 0 < r1 i
  r1_le : ∀ i, r1 i ≤ 1
  K_le_log : ∀ i, K i ≤ K1 * (1 + |Real.log R|) ^ N0
  d_le : ∀ i, 1 / |(T i).d| ≤ X
  K_le : ∀ i, K i ≤ K1 * X ^ N0
  r1_inv_le : ∀ i, (r1 i)⁻¹ ≤ K1 * X ^ N0
  scale : ∀ i, IsPregluingSheetScale (T i).d (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (filledDoublingT (T i).d + 12)
    C (K i) (r1 i) Λ0 (𝔯 i)

/-- **`𝒜₀` is an isomorphism** if the reference problem is solvable, with `‖𝒜₀‖ ≤ C(χ) + A X^N + 7` and `‖𝒜₀⁻¹‖ ≤ b`. The numbers `A`, `N`
depend only on the fixed constants of the norms and of the scale functions. -/
theorem exists_reference_operator_of_solvable {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (χ : ForceProfileCutoff) {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ}
      (T : I → ReferenceSheet) {R Kκ b : ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
      {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} (hR : 0 < R), 0 ≤ b →
      (∀ i j, filledDoublingA (T i).d + 1 ≤ ((T i).tF j).val) → (∀ i j, ((T i).tF j).val + 1 < filledDoublingT (T i).d + 12) → 4 * R * Kκ ≤ 1 →
      (∀ i, SheetHeightRadii (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (T i).κ Kκ) →
      ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 (K1 * (1 + |Real.log R|) ^ N0) b →
      ∀ (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
        (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) {X : ℝ}
        {K r1 : I → ℝ}, IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯 → 0 ≤ X →
        ∃ e : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH,
          (∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1.le eF eH x y ↔ e x = y) ∧
          (∀ x, ‖e x‖ ≤ (neckOperatorConstant χ + A * X ^ N + 7) * ‖x‖) ∧ ∀ y, ‖e.symm y‖ ≤ b * ‖y‖ := by
  refine (SheetOperatorData.exists_image hα hα1 N0 hδ hδ1 hC hΛ0 hc0 hK1).elim fun A h => h.elim fun N h => ⟨A, N, h.1, ?_⟩
  intro χ EF EH I _ _ _ SF SH T R Kκ b hF hH eF eH hR hb hfar htop hsmall hrad hinv 𝔯 h𝔯 X K r1 hs hX
  have hadm (i) : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) Kκ :=
    ⟨hα, hα1, hδ, hδ1, hc0, hC, hΛ0, hs.one_le_K i, hs.r1_pos i, hs.r1_le i, hsmall, hfar i, htop i, hrad i, hs.scale i⟩
  have himg (i) (u : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Space) := h.2 (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i) rfl rfl rfl (hadm i) (hs.d_le i)
    (hs.r1_inv_le i) (hs.K_le i) u
  have hB : 0 ≤ A * X ^ N := mul_nonneg h.1 (pow_nonneg hX N)
  exact exists_reference_equiv (Kκ := fun _ => Kκ) hadm hs.K_le_log hB hb himg hinv


end Steklov.Realization.Analytic
