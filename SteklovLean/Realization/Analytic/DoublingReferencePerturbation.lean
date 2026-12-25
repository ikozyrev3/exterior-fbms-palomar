module

public import SteklovLean.Realization.Analytic.DoublingSheetComparison
public import SteklovLean.Realization.Analytic.NormalizedForceBall

@[expose] public section

/-! **prop:operator on the sheets of thm:reference.** The centres of the sheets of `𝒜₀` (`normalized_reference_operator`) are the poles of the doubling
constructed in the modules `Realization.Finite`, each exactly once, and the neck lengths are those of its normalized weights. Hence `doubling_perturbation_map` applies to the
sheets of `𝒜₀`: `𝔯² (J_C - J_Y)` is a bounded linear map of norm `≤ B X^N √τ |log τ| d⁻²¹`, without hypotheses on the position of the centres. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_56ad0141_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The indices `i < n` are the residues modulo `n`. -/
def residueEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun := residue n
  invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
  left_inv := fun i => Fin.ext (residue_val i)
  right_inv := fun z => ZMod.natCast_zmod_val z

variable {γ b : ℕ} [NeZero γ] [NeZero b]

/-- The centres of the sheet and the poles of the construction. -/
def centreEquiv (γ b : ℕ) [NeZero γ] [NeZero b] : Fin γ ⊕ Fin b ≃ ZMod γ ⊕ ZMod b := Equiv.sumCongr (residueEquiv γ) (residueEquiv b)

/-- **The neck lengths of `𝒜₀` are `arcosh (R/a_e)`** with the waists `a_e` of the construction: the weights are the normalized weights of the balanced data. -/
theorem normalizedData_len {d : ℝ} (hd : 0 < d) (F : IndependentDoublingForces γ b) (z : AdmissibleCriticalDoublingCoordinates γ b d)
    (hz : z.val = input γ b (branchRadius γ b) d F) (e : Fin γ ⊕ Fin b) :
    (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len e = stackingCutLength (-Real.log (referenceWaist γ b d))
      (Sum.elim (referenceData γ b d z).fullWeight (referenceData γ b d z).boundaryWeight (centreEquiv γ b e)) := by
  change stackingCutLength _ (scaleWeight (input γ b (branchRadius γ b) d F) d (referenceWaist γ b d) e) = _
  rw [← hz]
  rcases e with i | i <;> rfl

/-- **The centres of the sheets of `𝒜₀` are the poles of the construction.** -/
theorem eventually_marks (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → ∀ (tF : Fin γ → Ici (filledDoublingA d)) θF θH,
      (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).Centres tF θF θH →
        DoublingMarks (referenceData γ b d z) (centreEquiv γ b) (sheetTau tF) (mixAngle θF θH) := by
  obtain ⟨-, D, hD, h⟩ := branchRadius_rate γ b
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos one_pos hD))]
    with d h1 (hd1 : d < 1) (hd2 : d < 1 / D) hd F hF z hz tF θF θH hc
  have hl : 0 < Real.log (1 / d) := Real.log_pos ((one_lt_div hd).mpr hd1)
  have h2 : D * d < 1 := by linarith [(lt_div_iff₀ hD).mp hd2]
  have hs (i : Fin γ) : pathShift (spikePath d (forcedCoordinates γ b (branchRadius γ b) d F)) d i =
      doublingOffset (input γ b (branchRadius γ b) d F) (residue γ i) := by
    unfold pathShift
    rw [spikePath_self]
    refine ite_eq_left ?_
    have h3 := ((doublingCoordinateDifference_abs_le _ _).2.2.2.2.1 (residue γ i)).trans (h1 F hF).1
    rw [show doublingOffset (regularPolygonDoublingCoordinates γ b) (residue γ i) = 0 from rfl, sub_zero] at h3
    refine h3.trans_lt ?_
    nlinarith
  obtain ⟨c1, c2, c3⟩ := hc
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · refine (c1 i).trans ?_
      change filledDoublingT d + pathShift (spikePath d (forcedCoordinates γ b (branchRadius γ b) d F)) d i =
        realizationCriticalHeight d + doublingOffset z.val (residue γ i)
      rw [hs, hz]
      rfl
    · rfl
  · rintro (i | i)
    · refine (c2 i).trans ?_
      change ((doublingAngle (spikePath d (forcedCoordinates γ b (branchRadius γ b) d F) d) (residue γ i) : ℝ) : AddCircle (2 * Real.pi)) =
        ((doublingAngle z.val (residue γ i) : ℝ) : AddCircle (2 * Real.pi))
      rw [spikePath_self, hz]
      rfl
    · refine (c3 i).trans ?_
      change ((doublingBoundaryAngle (spikePath d (forcedCoordinates γ b (branchRadius γ b) d F) d) (residue b i) : ℝ) : AddCircle (2 * Real.pi)) =
        ((doublingBoundaryAngle z.val (residue b i) : ℝ) : AddCircle (2 * Real.pi))
      rw [spikePath_self, hz]
      rfl

/-- The heights of the centres and the size of the cut radius, uniformly on the force ball. -/
theorem eventually_normalized_geometry (γ b : ℕ) [NeZero γ] [NeZero b] {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ hd : 0 < d, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      let q := normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)
      (∀ j, filledDoublingA d + 1 ≤ q.height j) ∧ (∀ j, q.height j + 1 < filledDoublingT d + 12) ∧ 4 * q.R * (B * (1 + |Real.log q.R|) ^ n) ≤ 1 := by
  obtain ⟨k, hk⟩ := normalized_of_paths (γ := γ) (b := b) (P := fun _ d q => (∀ j, filledDoublingA d + 1 ≤ q.height j) ∧
    (∀ j, q.height j + 1 < filledDoublingT d + 12) ∧ 4 * q.R * (B * (1 + |Real.log q.R|) ^ n) ≤ 1) (fun _ _ _ _ _ _ h => h) fun D y w h hw => by
      refine ⟨0, ?_⟩
      filter_upwards [eventually_centre_far (scaleOffsets h hw), eventually_centre_top (scaleOffsets h hw),
        (articleDoublingReferenceLogScale_tendsto_atTop (scaleOffsets h hw)).eventually (eventually_operator_small hB n)] with d a1 a2 a3
      have hRe : articleDoublingCutRadius (scaleOffsets h hw) d = 5 / 2 * Real.exp (-articleDoublingReferenceLogScale (scaleOffsets h hw) d / 2) :=
        articleDoublingReferenceCutRadius_eq_exp (scaleOffsets h hw) (hw.pos d)
      have hR : 0 < articleDoublingCutRadius (scaleOffsets h hw) d := hRe ▸ mul_pos (by norm_num) (Real.exp_pos _)
      exact ⟨a1, a2, a3 _ hR hRe⟩
  exact hk

/-- **prop:operator on the sheets of `𝒜₀`.** The sheets are those of `normalized_reference_operator`: centres at the force `F`, radius `R = (5/2)√τ`, any
radii `κ` with `κ⁻¹ ≤ k (1 + |log R|)^k`, any scale family `𝔯`. For every chart `Y` of the sheet `i` of the constructed doubling with the collars `Z` the
perturbation `𝔯² (J_C - J_Y)` is a bounded linear map of norm at most `B X^N √τ |log τ| d⁻²¹`. -/
theorem reference_sheet_perturbation_map (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C₁ C Λ0 c0 K1 : ℝ} (N0 k : ℕ)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2), ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      ∀ (hR : 0 < q.R) (tF : Fin γ → Ici (filledDoublingA d)) θF θH, q.Centres tF θF θH →
        ∀ (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
        (∀ r, SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole q.R tF) (κ r) (k * (1 + |Real.log q.R|) ^ k)) →
        let T : Bool → ReferenceSheet := fun r => (doublingSheetData hd hd1 tF θF θH q.matrix).toSheet (κ r) (G r)
        ∀ (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
          (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole q.R (T i).tF), 0 ≤ 𝔯 i p) {X : ℝ} {K r1 : Bool → ℝ},
        IsReferenceScaleFamily T q.R C Λ0 K1 X N0 K r1 𝔯 → ∀ (r : Bool) (i : Fin 2),
        let l := fun j => annulusRadius c (sheetTau tF j)
        ∀ Z : Fin γ ⊕ Fin b → ℂ → ExteriorAmbient,
          (∀ j, ChartPiece (1 / 20) (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c (sheetTau tF j) (mixAngle θF θH j) (l j) q.R (doublingOuter d τ A i) (Z j)) →
          ∃ L : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Space →L[ℝ] (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).src.Space,
            ‖L‖ ≤ B * X ^ N * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21) ∧
            (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).IsPerturbation (gluedChart q.R (sheetTau tF) (mixAngle θF θH) l (doublingOuter d τ A i) Z) L := by
  obtain ⟨B, N, hB, main⟩ := doubling_perturbation_map γ b hα hα1.le N0 hδ0 hδ hC₁ hC hΛ0 hc0 hK1
  refine ⟨B, N, hB, ?_⟩
  filter_upwards [main, eventually_marks γ b, eventually_normalized_geometry γ b (Nat.cast_nonneg k) k, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d main marks ⟨hd, geo⟩ (hd1 : d < 1 / 2)
  refine ⟨hd, hd1.le, ?_⟩
  intro F hF z hz c A τ q hR tF θF θH hc κ G hκ T 𝔯 h𝔯 X K r1 hs r i l Z hZ
  obtain ⟨g1, g2, g3⟩ := geo F hF
  have hadm : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r).Admissible C Λ0 (K r) (r1 r) (k * (1 + |Real.log q.R|) ^ k) :=
    ⟨hα, hα1, hδ0, hδ.le, hc0, hC, hΛ0, hs.one_le_K r, hs.r1_pos r, hs.r1_le r, g3, fun j => (g1 j).trans_eq (hc.1 j).symm,
      fun j => (congrArg (· + 1) (hc.1 j)).trans_lt (g2 j), hκ r, hs.scale r⟩
  exact main F hF z hz i (sheetOperatorData T hR α δ c0 𝔯 h𝔯 r) (centreEquiv γ b) rfl rfl rfl rfl rfl hadm (hs.d_le r) (hs.r1_inv_le r) (hs.K_le r)
    (marks hd F hF z hz tF θF θH hc) Z hZ


end Steklov.Realization.Analytic
