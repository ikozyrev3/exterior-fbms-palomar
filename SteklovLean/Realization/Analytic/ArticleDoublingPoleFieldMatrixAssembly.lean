module

public import SteklovLean.Realization.Analytic.ArticleDoublingBoundaryPoleFieldLimit
public import SteklovLean.Realization.Analytic.ArticleDoublingHalfHalfBoundaryPoleMatrixLimit
public import SteklovLean.Realization.Analytic.ArticleDoublingMatrixLimitAdapter

@[expose] public section

/-! Assemble the four exact §4 positive-genus pole-field blocks into one
finite matrix. Its limit is the article rank-one model, while identification
with the geometric regular-constant matrix remains a separate §7 obligation. -/

noncomputable section
open Filter Topology

namespace Steklov.Realization.Analytic

/-- The full matrix of actual §4 pole-field values after the article
`Ω_C` conjugation. Its four blocks use full or half source and receiver
families; the diagonal values are the corresponding physical regularizations.
This matrix is still distinct from the geometric monopole matrix `K`. -/
def articleDoublingOmegaConjugatedPoleFieldRegularMatrix
    {γ b : ℕ}
    (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (Q : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (d : ℝ) : Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  fun i j => match i, j with
  | Sum.inl i, Sum.inl j =>
      articleDoublingOmegaConjugatedFullPoleRegularMatrix P d i j
  | Sum.inl i, Sum.inr j =>
      articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix
        P.centres P.angles Q.toExactDoublingHalfCentreAngles d i j
  | Sum.inr i, Sum.inl j =>
      articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix
        P Q.toExactDoublingHalfCentreAngles d i j
  | Sum.inr i, Sum.inr j =>
      articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix Q d i j

/-- Every entry of the assembled actual pole-field matrix has the exact
positive-genus rank-one limit. The result combines the full/full, full/half,
half/full and half/half field-value theorems under their named §4 interfaces. -/
theorem articleDoublingOmegaConjugatedPoleFieldRegularMatrix_entry_tendsto
    {γ b : ℕ}
    (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (Q : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (i j : DoublingModelIndex γ b) :
    Tendsto
      (fun d : ℝ => d *
        articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q d i j)
      (𝓝[>] (0 : ℝ))
      (𝓝 (doublingModelSheetMatrix γ b i j)) := by
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hmodel : doublingModelSheetMatrix γ b
              (Sum.inl i) (Sum.inl j) = 2 * doublingModelCStar := by
            simp [doublingModelSheetMatrix, rankOneModelMatrix,
              doublingModelVector, doublingModelWeight]
            ring
          simpa [articleDoublingOmegaConjugatedPoleFieldRegularMatrix,
            hmodel] using
            articleDoublingOmegaConjugatedFullPoleRegularMatrix_entry_tendsto
              P i j
      | inr j =>
          have hmodel : doublingModelSheetMatrix γ b
              (Sum.inl i) (Sum.inr j) = 1 / 2 := by
            simp [doublingModelSheetMatrix, rankOneModelMatrix,
              doublingModelVector, doublingModelWeight]
            nlinarith [doublingModelCStar_sq]
          simpa [articleDoublingOmegaConjugatedPoleFieldRegularMatrix,
            hmodel] using
            articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix_entry_tendsto
              P.centres P.angles Q.toExactDoublingHalfCentreAngles i j
  | inr i =>
      cases j with
      | inl j =>
          have hmodel : doublingModelSheetMatrix γ b
              (Sum.inr i) (Sum.inl j) = 1 := by
            simp [doublingModelSheetMatrix, rankOneModelMatrix,
              doublingModelVector, doublingModelWeight, ← pow_two,
              doublingModelCStar_sq]
          simpa [articleDoublingOmegaConjugatedPoleFieldRegularMatrix,
            hmodel] using
            articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix_entry_tendsto
              P Q.toExactDoublingHalfCentreAngles i j
      | inr j =>
          have hmodel : doublingModelSheetMatrix γ b
              (Sum.inr i) (Sum.inr j) = doublingModelCStar / 2 := by
            simp [doublingModelSheetMatrix, rankOneModelMatrix,
              doublingModelVector, doublingModelWeight]
            calc
              doublingModelCStar * doublingModelCStar * doublingModelCStar =
                  doublingModelCStar * doublingModelCStar ^ 2 := by ring
              _ = doublingModelCStar * (1 / 2 : ℝ) := by
                    rw [doublingModelCStar_sq]
              _ = doublingModelCStar / 2 := by ring
          simpa [articleDoublingOmegaConjugatedPoleFieldRegularMatrix,
            hmodel] using
            articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix_entry_tendsto
              Q i j


/-- The assembled field-matrix limit supplies eventual inverse and uniform
operator bounds for its candidate normalized Green matrix, provided the exact
finite-doubling coupling equals the article value `Γ(γ,b)`. This theorem concerns the field matrix. Its identification with the matrix of the monopoles is proved in `Analytic.PoleMatrixHalf` (`mixGreen_eq`). -/
theorem eventually_articleDoublingOmegaConjugatedPoleFieldRegularMatrix_normalized_uniform_inverse
    {γ b : ℕ}
    (hγ : 1 ≤ γ) (hb : 1 ≤ b)
    (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (Q : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (hCoupling : P.centres.coupling = doublingModelGamma γ b) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∃ e : (DoublingModelIndex γ b → ℝ) ≃L[ℝ]
          (DoublingModelIndex γ b → ℝ),
        e.toContinuousLinearMap = positiveGenusMatrixActionCLM
          (articleDoublingNormalizedGreenMatrix P.centres
            (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d) ∧
        (∀ y, ‖e.symm y‖ ≤
          (2 * ‖(positiveGenusDoublingSheetLimitEquiv hγ hb).symm.toContinuousLinearMap‖) *
            ‖y‖) ∧
        ‖positiveGenusMatrixActionCLM
          (articleDoublingNormalizedGreenMatrix P.centres
            (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d)‖ ≤
          ‖positiveGenusMatrixActionCLM (doublingModelSheetLimit γ b)‖ + 1 := by
  apply eventually_articleDoublingNormalizedGreenMatrix_uniform_inverse
    hγ hb P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q)
    hCoupling
  intro i j
  exact articleDoublingOmegaConjugatedPoleFieldRegularMatrix_entry_tendsto
    P Q i j


end Steklov.Realization.Analytic
