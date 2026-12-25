module

public import SteklovLean.Realization.Analytic.ArticleDoublingPoleFieldMatrixAssembly
public import SteklovLean.Realization.Analytic.PoleIdentify

@[expose] public section

/-! The columns of the matrix `𝒢 = (log R) Id + 𝒦` that belong to full centres are the columns of the matrix of pole fields. -/

noncomputable section
open Filter Set Topology
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Interface

local instance localInstance_55c58d6b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {γ β : ℕ} (P : ExactDoublingFullPoleFieldFamily γ) (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) {α : ℝ≥0} {d : ℝ}
  {hd0 : FilledPole d} {hd : d ≤ 1 / 2} {c r0 D B K : ℝ} {t : Ici (filledDoublingA d)} {p : ℝ × ℝ → ℝ} {j : Fin γ}

/-- The monopole of the full centre `j` is the conjugated pole field at every point except the centre. -/
theorem IsFullMonopole.eq_poleField (h : IsFullMonopole α hd0 hd t c r0 D B p K) (hd1 : 0 < d) (hr0 : 0 < r0) (hD : 0 < D)
    (ht : t.val = articleDoublingFullCentreHeight P.centres d j) (hc : (c : AddCircle (2 * Real.pi)) = P.angles.angle d j)
    (hgap : filledDoublingA d + 11 ≤ t.val) (y : ℝ × ℝ) (hy : filledDoublingA d ≤ y.1) (hyc : 0 < holeDist t.val c y) :
    p y = articleDoublingOmegaConjugatedFullPoleField P d j y.1 y.2 := by
  have hgap' : filledDoublingA d < t.val := by linarith
  have hoff : (y.1, (y.2 : AddCircle (2 * Real.pi))) ≠ (articleDoublingFullCentreHeight P.centres d j, P.angles.angle d j) := by
    intro h0
    have h1 : y.1 = t.val := (congrArg Prod.fst h0).trans ht.symm
    have h2 : (y.2 : AddCircle (2 * Real.pi)) = (c : AddCircle (2 * Real.pi)) := (congrArg Prod.snd h0).trans hc.symm
    obtain ⟨n, hn⟩ : ∃ n : ℤ, y.2 = c + n * (2 * Real.pi) := by
      have h3 : ((y.2 - c : ℝ) : AddCircle (2 * Real.pi)) = 0 := by rw [AddCircle.coe_sub, h2, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h3
      rw [zsmul_eq_mul] at hn
      exact ⟨n, by linarith⟩
    refine hyc.ne' ?_
    have e : y = (t.val, c + n * (2 * Real.pi)) := Prod.ext h1 hn
    rw [e, holeDist_shift]
    simp [holeDist, wrap]
  have h1 := articleDoublingFullPoleField_eq_log_singular_add_regularPart_off_source P j (y.2 : AddCircle (2 * Real.pi)) hd1
    (filledDoublingC_lower hd) ((filledDoublingC_upper hd0.le).trans (by norm_num)) hd hy (by rw [← ht]; exact hgap') hoff
  rw [h.eq_greenRepresentative hr0 hD hgap' y hy hyc, articleOmega_end_eq_one hd0 hd (t.val, c) hgap, inv_one, one_mul,
    articleDoublingOmegaConjugatedFullPoleField, h1, greenRepresentative, ← ht, ← hc, ← AddCircle.coe_sub,
    filledDoublingArticleOmega_angle_independent hd0.le hd y.1 0 y.2]
  field_simp

/-- Its regular constant is the diagonal entry. -/
theorem IsFullMonopole.constant_eq_matrix (h : IsFullMonopole α hd0 hd t c r0 D B p K) (hr0 : 0 < r0) (hD : 0 < D)
    (ht : t.val = articleDoublingFullCentreHeight P.centres d j) (hgap : filledDoublingA d + 11 ≤ t.val) :
    K = articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q d (.inl j) (.inl j) := by
  rw [h.constant_eq hr0 hD hgap, ht]
  simp [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedFullPoleRegularMatrix,
    articleDoublingFullPoleDiagonalRegularCoefficient]

end

/-- **Columns of full centres.** For a full source centre `i` and any receiving centre `j`,
`𝒢_{ji} = (log R) δ_{ji} + 𝒦_{ji}`, where `𝒦` is the matrix of the pole fields. -/
theorem mixGreen_full_column {γ β : ℕ} (P : ExactDoublingFullPoleFieldFamily γ) (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β)
    {α : ℝ≥0} {d δ g D B R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hd1 : 0 < d) {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {pF : Fin γ → ℝ × ℝ → ℝ} {K : Fin γ → ℝ}
    (hF : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (g / 8) D B (pF i) (K i)) (hg : 0 < g) (hD : 0 < D)
    (hG : SheetGeometry g d tF θF θH) (htF : ∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j)
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) (hgap : ∀ j, filledDoublingA d + 11 ≤ (tF j).val)
    (i : Fin γ) (j : Fin γ ⊕ Fin β) :
    mixGreen hd0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j (.inl i) =
      (if j = .inl i then Real.log R else 0) + articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q d j (.inl i) := by
  match j with
  | .inl j =>
    by_cases hij : i = j
    · subst hij
      simp only [mixGreen, if_true]
      rw [(hF i).constant_eq_matrix P Q (by linarith) hD (htF i) (hgap i)]
    · have hji : ¬ (Sum.inl j : Fin γ ⊕ Fin β) = .inl i := fun h => hij (Sum.inl_injective h).symm
      have hpos : 0 < holeDist (tF i).val (θF i) ((tF j).val, θF j) := hg.trans_le (hG.full_full i j hij)
      simp only [mixGreen, if_neg hij, if_neg hji, zero_add]
      rw [(hF i).eq_poleField P hd1 (by linarith) hD (htF i) (hθF i) (hgap i) ((tF j).val, θF j) (tF j).property hpos]
      simp only [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedFullPoleRegularMatrix,
        if_neg (Ne.symm hij), htF j, hθF j]
  | .inr j =>
    have hpos : 0 < holeDist (tF i).val (θF i) (filledDoublingA d, θH j) := hg.trans_le (hG.full_half i j)
    simp only [mixGreen, reduceCtorEq, if_false, zero_add]
    rw [(hF i).eq_poleField P hd1 (by linarith) hD (htF i) (hθF i) (hgap i) (filledDoublingA d, θH j) le_rfl hpos]
    simp only [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix, hθH j]


end Steklov.Realization.Analytic
