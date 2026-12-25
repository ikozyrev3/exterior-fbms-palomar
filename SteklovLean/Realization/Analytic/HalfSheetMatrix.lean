module

public import SteklovLean.Realization.Analytic.MixedSheetMatrix

@[expose] public section

/-! lem:sheet for the doubling with half holes only (`γ = 0`, prop:genuszero). The matrix `𝒦` consists of the entries between half
centres. Its limit after multiplication by `d` and the coupling `Γ₀` differ from the case `γ ≥ 1`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_ab489918_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The matrix `𝒦` without full centres, on the index type of the general theorem. -/
def halfPoleRegularMatrix {β : ℕ} (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (d : ℝ) :
    Matrix (DoublingModelIndex 0 β) (DoublingModelIndex 0 β) ℝ :=
  (articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix Q d).submatrix (Equiv.emptySum (Fin 0) (Fin β))
    (Equiv.emptySum (Fin 0) (Fin β))

/-- The matrix `𝒢/|log τ|` on the half centres. -/
def halfNormalizedGreenMatrix {β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin 0))
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (d : ℝ) : Matrix (Fin β) (Fin β) ℝ := fun i j =>
  (Real.log (articleDoublingCutRadius offsets d) * (if i = j then 1 else 0) +
    articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix Q d i j) / |Real.log (offsets.waistScale d)|

theorem halfNormalizedGreenMatrix_tendsto {β : ℕ} (hβ : 1 ≤ β) (offsets : ExactDoublingCentreOffsets (Fin 0))
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : offsets.coupling = genusZeroModelGamma0 β) (i j : Fin β) :
    Tendsto (fun d => halfNormalizedGreenMatrix offsets Q d i j) (𝓝[>] (0 : ℝ)) (𝓝 (genusZeroModelSheetLimit β i j)) := by
  have hΓ0 := (genusZeroModelGamma0_pos hβ).ne'
  have hden : Tendsto (fun d : ℝ => d * |Real.log (offsets.waistScale d)|) (𝓝[>] (0 : ℝ)) (𝓝 (genusZeroModelGamma0 β)) := by
    simpa [hΓ] using tendsto_article_d_mul_abs_log_waist offsets
  have hlogR : Tendsto (fun d : ℝ => d * Real.log (articleDoublingCutRadius offsets d)) (𝓝[>] (0 : ℝ))
      (𝓝 (-genusZeroModelGamma0 β / 2)) := by
    simpa [hΓ] using tendsto_article_d_log_cut_radius offsets
  have hK := articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix_entry_tendsto Q i j
  have h := ((hlogR.mul_const (if i = j then (1 : ℝ) else 0)).add hK).div hden hΓ0
  have e : (-genusZeroModelGamma0 β / 2 * (if i = j then (1 : ℝ) else 0) + doublingModelCStar / 2) / genusZeroModelGamma0 β =
      genusZeroModelSheetLimit β i j := by
    simp only [genusZeroModelSheetLimit, Matrix.sub_apply, Matrix.smul_apply, genusZeroModelSheetMatrix_entry, Matrix.one_apply,
      smul_eq_mul]
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd0 : d ≠ 0 := ne_of_gt hd
  change (d * Real.log (articleDoublingCutRadius offsets d) * (if i = j then (1 : ℝ) else 0) +
    d * articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix Q d i j) / (d * |Real.log (offsets.waistScale d)|) = _
  rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ hd0]
  rfl

/-- The matrix `𝒢` without full centres has an inverse bounded uniformly in `d`. -/
theorem exists_halfGreenMatrix_equiv {β : ℕ} (hβ : 1 ≤ β) (offsets : ExactDoublingCentreOffsets (Fin 0))
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : offsets.coupling = genusZeroModelGamma0 β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ G : (Fin 0 ⊕ Fin β → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin β → ℝ),
      (∀ b, G b = (articleDoublingGreenMatrix offsets (halfPoleRegularMatrix Q) d).mulVec b) ∧
      1 ≤ |Real.log (offsets.waistScale d)| ∧
      (∀ m, ‖G.symm m‖ ≤ C / |Real.log (offsets.waistScale d)| * ‖m‖) ∧
      ∀ b, ‖G b‖ ≤ C * |Real.log (offsets.waistScale d)| * ‖b‖ := by
  refine greenMatrix_equiv_of_normalized offsets (halfPoleRegularMatrix Q)
    (C1 := 2 * ‖(genusZeroModelSheetLimitEquiv hβ).symm.toContinuousLinearMap‖)
    (C2 := ‖matrixActionCLM (genusZeroModelSheetLimit β)‖ + 1) (by positivity) (le_add_of_nonneg_left (norm_nonneg _)) ?_
  filter_upwards [eventually_genusZeroSheetLimit_uniform_inverse_of_entrywise_tendsto hβ (halfNormalizedGreenMatrix offsets Q)
    (halfNormalizedGreenMatrix_tendsto hβ offsets Q hΓ)] with d h
  obtain ⟨e, he, hinv, hnorm⟩ := h
  have hee (b : Fin β → ℝ) : e b = (halfNormalizedGreenMatrix offsets Q d).mulVec b := by
    have := congrArg (fun f => f b) he
    exact this
  let L : (Fin 0 ⊕ Fin β → ℝ) ≃ₗᵢ[ℝ] (Fin β → ℝ) :=
    { LinearEquiv.funCongrLeft ℝ ℝ (Equiv.emptySum (Fin 0) (Fin β)).symm with
      norm_map' := fun b => by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm b (.inr j))
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
        rcases i with i | i
        · exact i.elim0
        · exact norm_le_pi_norm (fun j : Fin β => b (.inr j)) i }
  have hL (b : Fin 0 ⊕ Fin β → ℝ) (j : Fin β) : L b j = b (.inr j) := rfl
  refine ⟨(L.toContinuousLinearEquiv.trans e).trans L.symm.toContinuousLinearEquiv, fun b => ?_, fun m => ?_, fun b => ?_⟩
  · refine L.injective ?_
    change L (L.symm (e (L b))) = _
    rw [L.apply_symm_apply, hee]
    funext i
    rw [hL]
    change ∑ j, halfNormalizedGreenMatrix offsets Q d i j * L b j =
      ∑ j, articleDoublingNormalizedGreenMatrix offsets (halfPoleRegularMatrix Q) d (.inr i) j * b j
    rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := Fin 0), zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL]
    congr 1
    simp [halfNormalizedGreenMatrix, articleDoublingNormalizedGreenMatrix, articleDoublingGreenMatrix, halfPoleRegularMatrix,
      Matrix.one_apply]
  · change ‖L.symm (e.symm (L m))‖ ≤ _
    rw [L.symm.norm_map]
    exact (hinv _).trans_eq (by rw [L.norm_map])
  · change ‖L.symm (e (L b))‖ ≤ _
    rw [L.symm.norm_map, hee]
    refine ((matrixActionCLM (halfNormalizedGreenMatrix offsets Q d)).le_opNorm (L b)).trans ?_
    rw [L.norm_map]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg b)

/-- **lem:sheet for the doubling with `β ≥ 1` half holes and no full hole** (`γ = 0`, coupling `Γ₀`). The conclusion is that of
`doubling_sheet_matrix`; the index type `Fin 0 ⊕ Fin β` is that of the half holes. No symmetry of the data is used. -/
theorem doubling_sheet_matrix_zero {β : ℕ} (hβ : 1 ≤ β) (offsets : ExactDoublingCentreOffsets (Fin 0))
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : offsets.coupling = genusZeroModelGamma0 β) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ,
    ∃ (B C : ℝ) (n : ℕ), 0 ≤ B ∧ 1 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (G : (Fin 0 ⊕ Fin β → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin β → ℝ)),
      0 < articleDoublingCutRadius offsets d ∧ articleDoublingCutRadius offsets d < 1 ∧
      (∀ b, G b = (articleDoublingGreenMatrix offsets (halfPoleRegularMatrix Q) d).mulVec b) ∧
      (∀ m, ‖G.symm m‖ ≤ C / |Real.log (offsets.waistScale d)| * ‖m‖) ∧
      (∀ m, ‖G.symm m‖ ≤ C * ‖m‖) ∧
      (∀ b, ‖G b‖ ≤ C * |Real.log (offsets.waistScale d)| * ‖b‖) ∧
      ∀ (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ) (θH : Fin β → ℝ),
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        ∀ Y : ∀ j, MixV (Fin 0) (Fin β) α j, ∃ u N,
          IsMixSheetSolution hα hα1 (FilledPole.of_pos hd0) hd (articleDoublingCutRadius offsets d) (fun j => (tF j).val)
            θF θH G.symm (B * (articleDoublingCutRadius offsets d * cutLog offsets d ^ n)) Y u N ∧
          (∀ k : ℕ, Bs * cutLog offsets d ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * cutLog offsets d ^ es →
            SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k) (filledDoublingT d + 12) u
              (B * cutLog offsets d ^ n * ‖Y‖)) ∧
          ∀ v : ℝ × ℝ → ℝ, IsBoundedPuncturedField (FilledPole.of_pos hd0).le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
            (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v →
          (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
            (articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) v) →
          (∀ j x, v (filledPhysicalRadialCurve (filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
            (mixHeight d (fun j => (tF j).val) j, mixAngle θF θH j) (mixArg j x) (articleDoublingCutRadius offsets d)) =
              mixV α j (Y j) x) →
          ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
            (∀ j, articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) <
              holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p) → v p = u p := by
  have h := sheet_matrix_of_green offsets (fun _ => Fin.elim0) Q.toExactDoublingHalfCentreAngles (fun h => absurd h (lt_irrefl 0))
    (halfPoleRegularMatrix Q) hα hα1 hδ hδ1 (exists_halfGreenMatrix_equiv hβ offsets Q hΓ)
    (by
      intro d g D B R hd0 hd hd1 tF θF θH pF K _ hg _ hG _ _ hθH _ j i
      rcases i with i | i
      · exact i.elim0
      rcases j with j | j
      · exact j.elim0
      exact mixGreen_half_half Q hα hα1 hδ hδ1 hd1 pF K hg hG hθH i j)
  refine h.imp fun Bs => Exists.imp fun ns h => ⟨h.1, fun {Es} hEs es => ?_⟩
  refine (h.2 hEs es).imp fun B => Exists.imp fun C => Exists.imp fun n h => ⟨h.1, h.2.1, h.2.2.mono fun d => ?_⟩
  refine Exists.imp fun hd0 => Exists.imp fun hd => Exists.imp fun G h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  exact fun tF θF θH hθH => h.2.2.2.2.2.2 tF θF θH (fun j => j.elim0) (fun j => j.elim0) hθH


end Steklov.Realization.Analytic
