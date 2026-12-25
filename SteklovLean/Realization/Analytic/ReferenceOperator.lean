module

public import SteklovLean.Realization.Analytic.ReferenceSolvable

@[expose] public section

/-! **thm:reference in the norms of def:broken**: the reference operator `𝒜₀` is an isomorphism from the broken height space with the source
coefficients to the data, bounded in both directions. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_d6089785_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section broken
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e)
  (hH : ∀ e, neckDNThreshold ≤ SH e) (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ)
  (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)


variable {α} {hF hH T hR δ c0 𝔯 h𝔯} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {eF : EF × Bool ≃ Σ i, Fin (T i).γ}
  {eH : EH × Bool ≃ Σ i, Fin (T i).β} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}

/-- **thm:reference as an isomorphism of the spaces of def:broken.** Suppose the images of heights on the sheets are bounded by `B`, and the
reference problem has exactly one solution, of norm at most `b J` for data of norm `J`. Then the relation `𝒜₀` is the graph of a continuous
linear equivalence, with norm at most `a = C(χ) + B + 7` and inverse of norm at most `b`. -/
theorem exists_reference_equiv (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax B b : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hS : ∀ i (u : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Space), ∃ q Y W, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsImage u q Y W ∧
      ‖q‖ ≤ B * ‖u‖ ∧ ‖Y‖ ≤ 2 * ‖u‖ ∧ ‖W‖ ≤ 6 * ‖u‖)
    (hinv : ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 Kmax b) :
    ∃ e : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH,
      (∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ↔ e x = y) ∧ (∀ x, ‖e x‖ ≤ (neckOperatorConstant χ + B + 7) * ‖x‖) ∧
      ∀ y, ‖e.symm y‖ ≤ b * ‖y‖ := by
  exact exists_equiv_of_relation (fun c _ _ _ _ hx hx' => hx.combination h c hx')
    (fun x => exists_brokenData hB x fun i => hS i (x.2 i)) (fun y hy => hy.data_eq_zero h) (fun y => hinv.exists_height h hKmax hb y)
    (fun x hx => hinv.height_eq_zero h hKmax hx)
end broken


end Steklov.Realization.Analytic
