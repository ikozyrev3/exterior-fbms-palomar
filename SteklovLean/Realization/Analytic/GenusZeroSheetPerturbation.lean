module

public import SteklovLean.Realization.Analytic.DoublingReferencePerturbation

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator on the sheets of the doubling with genus zero.** The data of prop:genuszero form a family of doublings (`genusZero_doublingFamily`), so the theorems on the collars, the
cuts and the sheets hold for them. The sheets of the reference operator `genusZero_reference_operator` have their centres at the poles of the construction, and the perturbation
`𝔯² (J_C - J_Y)` on them is a bounded linear map of norm `≤ B X^N √τ |log τ| d⁻²¹`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_ef41aa35_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {b : ℕ}

/-- The centres of the sheet and the poles of the construction, genus zero. -/
def polygonEquiv (b : ℕ) [NeZero b] : Fin 0 ⊕ Fin b ≃ Fin 0 ⊕ ZMod b := Equiv.sumCongr (Equiv.refl _) (residueEquiv b)

/-- **The centres of the sheets of `𝒜₀` are the poles of the construction.** -/
theorem genusZero_marks [NeZero b] {d : ℝ} (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ) {θH : Fin b → ℝ}
    (hH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j) :
    DoublingMarks (genusZeroNativeData b d) (polygonEquiv b) (sheetTau tF) (mixAngle θF θH) := by
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · exact i.elim0
    · rfl
  · rintro (i | i)
    · exact i.elim0
    · exact (hH i).trans (phase_residue i).symm


/-- **prop:operator on the sheets of `𝒜₀`, genus zero.** The sheets are those of `genusZero_reference_operator`: centres at the vertices of the regular polygon, radius `R = (5/2)√τ`, any
radii `κ` with `κ⁻¹ ≤ k (1 + |log R|)^k`, any scale family `𝔯`. For every chart `Y` of the sheet `i` of the constructed doubling with the collars `Z` the perturbation
`𝔯² (J_C - J_Y)` is a bounded linear map of norm at most `B X^N √τ |log τ| d⁻²¹`. -/
theorem genusZero_reference_perturbation_map (hb : 1 ≤ b) [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C₁ C Λ0 c0 K1 : ℝ} (N0 k : ℕ)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2),
      let c := realizationCriticalParameter d
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let R := articleDoublingCutRadius (genusZeroOffsets hb) d
      let M := articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d
      ∀ (hR : 0 < R) (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ) (θH : Fin b → ℝ), (∀ j, (θH j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j) →
        ∀ (κ : Bool → Fin 0 ⊕ Fin b → ℝ) (G : Bool → (Fin 0 ⊕ Fin b → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin b → ℝ)),
        (∀ r, SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) (κ r) (k * (1 + |Real.log R|) ^ k)) →
        let T : Bool → ReferenceSheet := fun r => (doublingSheetData hd hd1 tF θF θH M).toSheet (κ r) (G r)
        ∀ (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
          (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) {X : ℝ} {K r1 : Bool → ℝ},
        IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯 → ∀ (r : Bool) (i : Fin 2),
        let l := fun j => annulusRadius c (sheetTau tF j)
        ∀ Z : Fin 0 ⊕ Fin b → ℂ → ExteriorAmbient,
          (∀ j, ChartPiece (1 / 20) (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c (sheetTau tF j) (mixAngle θF θH j) (l j) R (doublingOuter d τ A i) (Z j)) →
          ∃ L : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Space →L[ℝ] (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).src.Space,
            ‖L‖ ≤ B * X ^ N * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21) ∧
            (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).IsPerturbation (gluedChart R (sheetTau tF) (mixAngle θF θH) l (doublingOuter d τ A i) Z) L := by
  obtain ⟨B, N, hB, main⟩ := doubling_perturbation_map_family (genusZero_doublingFamily b) hα hα1.le N0 hδ0 hδ hC₁ hC hΛ0 hc0 hK1
  refine ⟨B, N, hB, ?_⟩
  filter_upwards [main, (articleDoublingReferenceLogScale_tendsto_atTop (genusZeroOffsets hb)).eventually (eventually_operator_small (Nat.cast_nonneg (α := ℝ) k) k),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with d main small (hd : 0 < d) (hd1 : d < 1 / 2)
  refine ⟨hd, hd1.le, ?_⟩
  intro c A τ R M hR tF θF θH hH κ G hκ T 𝔯 h𝔯 X K r1 hs r i l Z hZ
  have hsm := small R hR (articleDoublingReferenceCutRadius_eq_exp (genusZeroOffsets hb) (genusZeroWaist_pos b d))
  have hadm : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 (K r) (r1 r) (k * (1 + |Real.log R|) ^ k) :=
    ⟨hα, hα1, hδ0, hδ.le, hc0, hC, hΛ0, hs.one_le_K r, hs.r1_pos r, hs.r1_le r, hsm, fun j => j.elim0, fun j => j.elim0, hκ r, hs.scale r⟩
  exact main _ _ ⟨rfl, rfl⟩ i (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r) (polygonEquiv b) rfl rfl rfl rfl rfl hadm (hs.d_le r) (hs.r1_inv_le r) (hs.K_le r)
    (genusZero_marks tF θF hH) Z hZ


end Steklov.Realization.Analytic
