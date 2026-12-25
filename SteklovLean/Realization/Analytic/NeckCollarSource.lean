module

public import SteklovLean.Realization.Analytic.NeckFiniteZero
public import SteklovLean.Realization.Analytic.NeckFirstODE

@[expose] public section

/-! # Bounded collar continuation of a finite-neck source
The continuation equals the source on [-S,S] and vanishes outside [-S-1,S+1].
It is continuous and preserves the uniform bound. Higher source regularity
and Hölder bounds are separate obligations.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- Linear taper across each unit collar, clipped to [0,1]. -/
def collarCutoff (S t : ℝ) : ℝ := max 0 (min 1 (S + 1 - |t|))

theorem continuous_collarCutoff (S : ℝ) : Continuous (collarCutoff S) := by
  unfold collarCutoff
  fun_prop

theorem collarCutoff_nonneg (S t : ℝ) : 0 ≤ collarCutoff S t := le_max_left _ _

theorem collarCutoff_le_one (S t : ℝ) : collarCutoff S t ≤ 1 := by
  exact max_le (by norm_num) (min_le_left _ _)

theorem collarCutoff_on_neck {S t : ℝ} (ht : t ∈ Set.Icc (-S) S) :
    collarCutoff S t = 1 := by
  have h := abs_le.mpr ht
  dsimp [collarCutoff]
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem collarCutoff_zero {S t : ℝ} (ht : S + 1 ≤ |t|) : collarCutoff S t = 0 := by
  dsimp [collarCutoff]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Finite source continued constantly first, then tapered in unit collars. -/
def collarSource {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) (t : ℝ) : ℝ :=
  collarCutoff S t * extendNeckSource hS q t

theorem continuous_collarSource {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) : Continuous (collarSource hS q) :=
  (continuous_collarCutoff S).mul (continuous_extendNeckSource hS hq)

@[simp] theorem collarSource_on_neck {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) (t : Set.Icc (-S) S) : collarSource hS q t = q t := by
  simp only [collarSource, collarCutoff_on_neck t.property, one_mul, extendNeckSource_on_neck]

theorem collarSource_zero {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ)
    {t : ℝ} (ht : S + 1 ≤ |t|) : collarSource hS q t = 0 := by
  simp only [collarSource, collarCutoff_zero ht, zero_mul]

theorem abs_collarSource_le {S Q : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : ∀ t, |q t| ≤ Q) (t : ℝ) :
    |collarSource hS q t| ≤ Q := by
  rw [collarSource, abs_mul, abs_of_nonneg (collarCutoff_nonneg S t)]
  calc
    collarCutoff S t * |extendNeckSource hS q t| ≤ 1 * Q :=
      mul_le_mul (collarCutoff_le_one S t) (abs_extendNeckSource_le hS hq t)
        (abs_nonneg _) (by norm_num)
    _ = Q := one_mul _

theorem hasCompactSupport_collarSource {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) : HasCompactSupport (collarSource hS q) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S-1) (b := S+1))
  intro t ht
  by_contra hnot
  have hdist : S + 1 ≤ |t| := by
    have hn : ¬ (-S - 1 ≤ t ∧ t ≤ S + 1) := hnot
    rw [not_and_or] at hn
    rcases hn with h | h
    · have ha := neg_le_abs t
      linarith
    · have ha := le_abs_self t
      linarith
  exact ht (collarSource_zero hS q hdist)


/-- Actual integrability of the weight needed by the first-mode projection. -/
theorem integrable_firstField_collarSource {S : ℝ} (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) :
    MeasureTheory.Integrable (fun t => firstField t * collarSource hS q t) := by
  have hc : Continuous firstField := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_firstField t).continuousAt
  exact (hc.mul (continuous_collarSource hS hq)).integrable_of_hasCompactSupport
    ((hasCompactSupport_collarSource hS q).mul_left)

end Steklov.Realization.Analytic.Neck
