module

public import SteklovLean.Realization.Analytic.BrokenReflectionAction
public import SteklovLean.Realization.Analytic.GenusZeroReflections

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The scale functions of the sheets are invariant under the reflections** (prop:matrixzero): `𝔯 = λ(t) min(1, dist)` depends only on the
height and on the least distance to the centres, and a reflection permutes the centres. So the hypothesis of
`genusZero_invariant_operator` on the scale function can be satisfied. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_e68f0906_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem ReferenceSheet.IsReflection.scale_invariant {T : ReferenceSheet} {c : ℝ} {ς : Fin T.β → Fin T.β} (h : T.IsReflection c ς)
    {𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ} (h𝔯 : ScaleInvariant (sheetTau T.tF) (mixAngle T.θF T.θH) 𝔯) (p : FilledCylinder (filledDoublingA T.d)) :
    𝔯 (cylReflect c p) = 𝔯 p := by
  refine h𝔯 (cylReflect c) (fun _ => rfl) (fun p s => ⟨fun hs j => ?_, fun hs j => ?_⟩) p
  · match j with
    | .inl k => exact (h.isEmpty.false k).elim
    | .inr k =>
      have h1 : s ≤ centreDist (filledDoublingA T.d) (T.θH (ς k)) (cylReflect c p) := hs (.inr (ς k))
      rw [centreDist_reflect (h.angle (ς k)), h.invol] at h1
      exact h1
  · match j with
    | .inl k => exact (h.isEmpty.false k).elim
    | .inr k => exact (hs (.inr (ς k))).trans_eq (centreDist_reflect (h.angle k) p).symm

/-- **Invariant scale functions exist for the data of prop:genuszero**, for all small `d` and for all radii `κ` and matrices `G`. -/
theorem genusZero_invariant_scales {b : ℕ} (hb : 1 ≤ b) :
    ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (hd0 : 0 < d) (hd : d ≤ 1 / 2) tF θF θH,
      (∀ j, (θH j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j) →
      ∀ (M : Matrix (Fin 0 ⊕ Fin b) (Fin 0 ⊕ Fin b) ℝ), M = articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d →
      ∀ (κ : Bool → Fin 0 ⊕ Fin b → ℝ) (G : Bool → (Fin 0 ⊕ Fin b → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin b → ℝ)),
      ∃ (K r1 : Bool → ℝ) (𝔯 : Bool → FilledCylinder (filledDoublingA d) → ℝ),
        (∀ i, ∀ p ∈ sheetClosedDomain (sheetTau tF) (mixAngle θF θH) (sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) tF), 0 ≤ 𝔯 i p) ∧
        IsReferenceScaleFamily (fun i : Bool => (doublingSheetData hd0 hd tF θF θH M).toSheet (κ i) (G i))
          (articleDoublingCutRadius (genusZeroOffsets hb) d) 3 3 K1 (1 / d) 10 K r1 𝔯 ∧
        ∀ (k : Fin b) i p, 𝔯 i (cylReflect (θH k + θH k) p) = 𝔯 i p := by
  obtain ⟨K1, hK1, h⟩ := genusZero_reference_scales hb
  refine ⟨K1, hK1, h.mono fun d h hd0 hd tF θF θH hθ M hM κ G => ?_⟩
  subst hM
  obtain ⟨K, r1, 𝔯, h1, h2, h3⟩ := h hd0 hd tF θF θH hθ κ G
  exact ⟨K, r1, 𝔯, h1, h2, fun k i p => ((genusZero_isBrokenReflection hb hd0 hd tF θF θH hθ
    (articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d) κ G k).sheet i).scale_invariant (h3 i) p⟩


end Steklov.Realization.Analytic
