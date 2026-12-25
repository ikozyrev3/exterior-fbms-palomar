module

public import SteklovLean.Realization.Analytic.ArticleDoublingCentreGeometry
public import SteklovLean.Realization.Analytic.DoublingPositiveGenusMatrixLimitInverse
public import SteklovLean.Realization.Analytic.FilledCorrectionArticleCutRadius

@[expose] public section

/-! Exact adapters for the positive-genus doubling matrix limits in §7.

The scalar waist limit is derived from the named finite-doubling offset
interface. The matrix adapter below remains conditional only on the article's
regular-constant limit `d K → K₀`; it does not postulate that limit as a
conclusion of the geometric construction.
-/

noncomputable section
open Filter Topology

namespace Steklov.Realization.Analytic

/-- The exact logarithmic waist estimate in the finite-doubling interface
implies `d log τ → -Γ`. -/
theorem tendsto_article_d_log_waist
    {ι : Type*}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets ι) :
    Tendsto (fun d : ℝ => d * Real.log (data.waistScale d))
      (𝓝[>] (0 : ℝ)) (𝓝 (-data.coupling)) := by
  have herrorBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      |d * Real.log (data.waistScale d) + data.coupling| ≤
        data.C * (d * Real.log (1 / d)) := by
    filter_upwards [data.waistScale_log_bound, self_mem_nhdsWithin]
      with d hwaist hdpos
    have hdp : 0 < d := by simpa using hdpos
    have hcancel : d * (Real.log (data.waistScale d) + data.coupling / d) =
        d * Real.log (data.waistScale d) + data.coupling := by
      field_simp [hdp.ne']
    calc
      |d * Real.log (data.waistScale d) + data.coupling| =
          |d * (Real.log (data.waistScale d) + data.coupling / d)| :=
            congrArg abs hcancel.symm
      _ = d * |Real.log (data.waistScale d) + data.coupling / d| := by
            rw [abs_mul, abs_of_pos hdp]
      _ ≤ d * (data.C * Real.log (1 / d)) :=
            mul_le_mul_of_nonneg_left hwaist hdp.le
      _ = data.C * (d * Real.log (1 / d)) := by ring
  have herrorUpper : Tendsto (fun d : ℝ =>
      data.C * (d * Real.log (1 / d))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_article_d_log_inv_d_zero.const_mul data.C
  have herrorLower : Tendsto (fun d : ℝ =>
      -(data.C * (d * Real.log (1 / d)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, neg_one_mul] using herrorUpper.const_mul (-1)
  have herror : Tendsto (fun d : ℝ =>
      d * Real.log (data.waistScale d) + data.coupling)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' herrorLower herrorUpper
    · filter_upwards [herrorBound] with d hd
      exact (abs_le.mp hd).1
    · filter_upwards [herrorBound] with d hd
      exact (abs_le.mp hd).2
  have hlog : Tendsto (fun d : ℝ => d * Real.log (data.waistScale d))
      (𝓝[>] (0 : ℝ)) (𝓝 (-data.coupling)) := by
    have h := herror.add_const (-data.coupling)
    simpa [add_assoc] using h
  exact hlog

/-- The exact logarithmic waist estimate in the finite-doubling interface
implies the article's coupling limit `d s → Γ`, where `s=|log τ|`. -/
theorem tendsto_article_d_mul_abs_log_waist
    {ι : Type*}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets ι) :
    Tendsto (fun d : ℝ => d * |Real.log (data.waistScale d)|)
      (𝓝[>] (0 : ℝ)) (𝓝 data.coupling) := by
  have habs : Tendsto (fun d : ℝ =>
      |d * Real.log (data.waistScale d)|)
      (𝓝[>] (0 : ℝ)) (𝓝 data.coupling) := by
    simpa [abs_neg, abs_of_pos data.coupling_pos] using
      (tendsto_article_d_log_waist data).abs
  have heq : (fun d : ℝ => d * |Real.log (data.waistScale d)|) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => |d * Real.log (data.waistScale d)|) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hdp : 0 < d := by simpa using hd
    rw [abs_mul, abs_of_pos hdp]
  exact (tendsto_congr' heq).mpr habs

/-- The exact finite-dimensional article matrix `G = (log R) I + K` on the
positive-genus doubling carrier. -/
def articleDoublingGreenMatrix
    {γ b : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets
      (Fin γ))
    (K : ℝ → Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ)
    (d : ℝ) : Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  Real.log (articleDoublingCutRadius data d) • 1 + K d

/-- Normalize the article Green matrix by `s=|log τ|` entrywise. -/
def articleDoublingNormalizedGreenMatrix
    {γ b : ℕ}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets
      (Fin γ))
    (K : ℝ → Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ)
    (d : ℝ) : Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  fun i j => articleDoublingGreenMatrix data K d i j /
    |Real.log (data.waistScale d)|

/-- Under the exact coupling identity, `d log R` has the diagonal correction
limit used in Proposition `prop:matrixdouble`. -/
theorem tendsto_article_d_log_cut_radius
    {ι : Type*}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets ι) :
    Tendsto (fun d : ℝ => d * Real.log (articleDoublingCutRadius data d))
      (𝓝[>] (0 : ℝ)) (𝓝 (-data.coupling / 2)) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hconstant : Tendsto (fun d : ℝ => d * Real.log (5 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.mul_const (Real.log (5 / 2))
  have hlog := tendsto_article_d_log_waist data
  have hhalf : Tendsto (fun d : ℝ => d * Real.log (data.waistScale d) / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-data.coupling / 2)) := by
    simpa [div_eq_mul_inv, mul_assoc] using hlog.mul_const (1 / 2 : ℝ)
  have hsum := hconstant.add hhalf
  have heq : (fun d : ℝ => d * Real.log (articleDoublingCutRadius data d)) =ᶠ[
      𝓝[>] (0 : ℝ)] (fun d => d * Real.log (5 / 2) +
        d * Real.log (data.waistScale d) / 2) := by
    filter_upwards [data.waistScale_pos] with d hτ
    rw [show articleDoublingCutRadius data d = realizationArticleCutRadius
        (data.waistScale d) by rfl]
    rw [log_realizationArticleCutRadius hτ]
    ring
  exact (tendsto_congr' heq).mpr (by simpa using hsum)

/-- If the article's regular-constant matrix satisfies its stated limit
`d K → K₀`, then its normalized Green matrix converges entrywise to the exact
sheet block `K₀/Γ - I/2`. The waist limit and logarithmic diagonal term are
derived here from `ExactDoublingCentreOffsets`; only `d K → K₀` remains an
explicit geometric antecedent. -/
theorem articleDoublingNormalizedGreenMatrix_tendsto_of_regularConstant
    {γ b : ℕ}
    (hγ : 1 ≤ γ) (hb : 1 ≤ b)
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets
      (Fin γ))
    (K : ℝ → Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ)
    (hCoupling : data.coupling = doublingModelGamma γ b)
    (hK : ∀ i j, Tendsto (fun d : ℝ => d * K d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelSheetMatrix γ b i j))) :
    ∀ i j, Tendsto (fun d : ℝ => articleDoublingNormalizedGreenMatrix data K d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelSheetLimit γ b i j)) := by
  intro i j
  let δ : ℝ := if i = j then 1 else 0
  have hΓpos : 0 < doublingModelGamma γ b := doublingModelGamma_pos hγ hb
  have hΓne : doublingModelGamma γ b ≠ 0 := hΓpos.ne'
  have hden : Tendsto (fun d : ℝ => d * |Real.log (data.waistScale d)|)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelGamma γ b)) := by
    simpa [hCoupling] using tendsto_article_d_mul_abs_log_waist data
  have hlogR : Tendsto (fun d : ℝ => d *
      Real.log (articleDoublingCutRadius data d))
      (𝓝[>] (0 : ℝ)) (𝓝 (-doublingModelGamma γ b / 2)) := by
    simpa [hCoupling] using tendsto_article_d_log_cut_radius data
  have hdiag : Tendsto (fun d : ℝ =>
      (d * Real.log (articleDoublingCutRadius data d)) * δ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((-doublingModelGamma γ b / 2) * δ)) :=
    hlogR.mul_const δ
  have hnum : Tendsto (fun d : ℝ =>
      d * articleDoublingGreenMatrix data K d i j)
      (𝓝[>] (0 : ℝ))
      (𝓝 (doublingModelSheetMatrix γ b i j +
        (-doublingModelGamma γ b / 2) * δ)) := by
    have hsum := (hK i j).add hdiag
    have heq : (fun d : ℝ => d * articleDoublingGreenMatrix data K d i j) =
        (fun d => d * K d i j +
          (d * Real.log (articleDoublingCutRadius data d)) * δ) := by
      funext d
      by_cases hij : i = j
      · simp [articleDoublingGreenMatrix, δ, hij]; ring
      · simp [articleDoublingGreenMatrix, δ, hij]
    exact heq ▸ hsum
  have hquot := hnum.div hden hΓne
  have hdenNe : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      d * |Real.log (data.waistScale d)| ≠ 0 := hden.eventually_ne hΓne
  have heq : (fun d : ℝ =>
      articleDoublingGreenMatrix data K d i j /
        |Real.log (data.waistScale d)|) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => (d * articleDoublingGreenMatrix data K d i j) /
        (d * |Real.log (data.waistScale d)|)) := by
    filter_upwards [self_mem_nhdsWithin, hdenNe] with d hd hds
    have hdp : 0 < d := by simpa using hd
    field_simp [hdp.ne', hds]
  have hentry :
      (doublingModelSheetMatrix γ b i j +
        (-doublingModelGamma γ b / 2) * δ) / doublingModelGamma γ b =
        doublingModelSheetLimit γ b i j := by
    rw [doublingModelSheetLimit]
    by_cases hij : i = j
    · simp [δ, hij, Matrix.sub_apply, Matrix.smul_apply]
      field_simp [hΓne]
      ring
    · simp [δ, hij, Matrix.sub_apply, Matrix.smul_apply]
      rw [div_eq_mul_inv]
      ring
  have hquot' : Tendsto (fun d : ℝ =>
      (d * articleDoublingGreenMatrix data K d i j) /
        (d * |Real.log (data.waistScale d)|))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((doublingModelSheetMatrix γ b i j +
        (-doublingModelGamma γ b / 2) * δ) / doublingModelGamma γ b)) := hquot
  exact (tendsto_congr' heq).mpr (by simpa [hentry] using hquot')

/-- The conditional exact article matrix limit supplies the eventual inverse
and uniform operator bounds in the positive-genus sheet block. -/
theorem eventually_articleDoublingNormalizedGreenMatrix_uniform_inverse
    {γ b : ℕ}
    (hγ : 1 ≤ γ) (hb : 1 ≤ b)
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets
      (Fin γ))
    (K : ℝ → Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ)
    (hCoupling : data.coupling = doublingModelGamma γ b)
    (hK : ∀ i j, Tendsto (fun d : ℝ => d * K d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelSheetMatrix γ b i j))) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∃ e : (DoublingModelIndex γ b → ℝ) ≃L[ℝ]
          (DoublingModelIndex γ b → ℝ),
        e.toContinuousLinearMap = positiveGenusMatrixActionCLM
          (articleDoublingNormalizedGreenMatrix data K d) ∧
        (∀ y, ‖e.symm y‖ ≤
          (2 * ‖(positiveGenusDoublingSheetLimitEquiv hγ hb).symm.toContinuousLinearMap‖) *
            ‖y‖) ∧
        ‖positiveGenusMatrixActionCLM (articleDoublingNormalizedGreenMatrix data K d)‖ ≤
          ‖positiveGenusMatrixActionCLM (doublingModelSheetLimit γ b)‖ + 1 := by
  apply eventually_positiveGenusDoublingSheetLimit_uniform_inverse_of_entrywise_tendsto
    hγ hb
  exact articleDoublingNormalizedGreenMatrix_tendsto_of_regularConstant
    hγ hb data K hCoupling hK

end Steklov.Realization.Analytic
