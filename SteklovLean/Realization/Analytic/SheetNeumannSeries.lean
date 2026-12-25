module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

/-! The algebra of lem:sheet. The value traces are `A₀ z + E z` and the derivative traces `N₀ z + E' z`, where
`z = (𝖻, 𝖿)`, `A₀ = diag(𝒢, Id)`, `N₀ (𝖻, 𝖿) = -𝖻 + |∂_φ| 𝖿`, and `E, E'` are small. Every value trace is attained by exactly
one `z`, and the derivative trace is `N₀ A₀⁻¹ y` up to an error with an explicit constant. -/

noncomputable section
namespace Steklov.Realization.Analytic

theorem sheet_neumannSeries {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A0 : Z ≃L[ℝ] Z) (E : Z →L[ℝ] Z) (N0 E' : Z →L[ℝ] W) {C K ε : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hinv : ∀ y, ‖A0.symm y‖ ≤ C * ‖y‖) (hE : ‖E‖ ≤ ε) (hE' : ‖E'‖ ≤ ε)
    (hN : ‖N0‖ ≤ K) (hsmall : C * ε ≤ 1 / 2) (y : Z) :
    ∃ z : Z, (A0 z + E z = y ∧ ∀ z', A0 z' + E z' = y → z' = z) ∧ ‖z‖ ≤ 2 * C * ‖y‖ ∧
      ‖N0 z + E' z - N0 (A0.symm y)‖ ≤ 2 * C * (K * C + 1) * ε * ‖y‖ := by
  let B : Z →L[ℝ] Z := -((A0.symm : Z →L[ℝ] Z).comp E)
  have hBz (z : Z) : ‖A0.symm (E z)‖ ≤ 1 / 2 * ‖z‖ := by
    calc ‖A0.symm (E z)‖ ≤ C * ‖E z‖ := hinv _
      _ ≤ C * (ε * ‖z‖) := mul_le_mul_of_nonneg_left
          ((E.le_opNorm z).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg z))) hC
      _ = C * ε * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)
  have hB : ‖B‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2) fun z => ?_)
      (by norm_num : (1 / 2 : ℝ) < 1)
    change ‖-(A0.symm (E z))‖ ≤ _
    rw [norm_neg]
    exact hBz z
  let v := Units.oneSub B hB
  let z : Z := (↑v⁻¹ : Z →L[ℝ] Z) (A0.symm y)
  have hz : z + A0.symm (E z) = A0.symm y := by
    have h1 : (↑v : Z →L[ℝ] Z) z = A0.symm y := by
      change ((↑v : Z →L[ℝ] Z) * (↑v⁻¹ : Z →L[ℝ] Z)) (A0.symm y) = _
      rw [Units.mul_inv]
      rfl
    have h2 : (↑v : Z →L[ℝ] Z) z = z + A0.symm (E z) := by
      change z - -(A0.symm (E z)) = _
      rw [sub_neg_eq_add]
    rw [← h2, h1]
  have hzy : A0 z + E z = y := by
    have h1 := congrArg A0 hz
    rwa [map_add, A0.apply_symm_apply, A0.apply_symm_apply] at h1
  have hzn : ‖z‖ ≤ 2 * C * ‖y‖ := by
    have h1 : ‖z‖ ≤ ‖A0.symm y‖ + ‖A0.symm (E z)‖ := by
      calc ‖z‖ = ‖A0.symm y - A0.symm (E z)‖ := congrArg norm (eq_sub_of_add_eq hz)
        _ ≤ _ := norm_sub_le _ _
    linarith [hinv y, hBz z]
  refine ⟨z, ⟨hzy, fun z' hz' => ?_⟩, hzn, ?_⟩
  · have h1 : A0 (z' - z) + E (z' - z) = 0 := by
      rw [map_sub, map_sub, show A0 z' - A0 z + (E z' - E z) = (A0 z' + E z') - (A0 z + E z) by abel, hz', hzy, sub_self]
    have h2 : z' - z = -(A0.symm (E (z' - z))) := by
      have h3 := congrArg A0.symm h1
      rw [map_add, A0.symm_apply_apply, map_zero] at h3
      exact eq_neg_of_add_eq_zero_left h3
    have h4 : ‖z' - z‖ ≤ 1 / 2 * ‖z' - z‖ := by
      calc ‖z' - z‖ = ‖A0.symm (E (z' - z))‖ := by
            conv_lhs => rw [h2, norm_neg]
        _ ≤ _ := hBz _
    have h5 : ‖z' - z‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h5)
  · have hEz : ‖E z‖ ≤ ε * ‖z‖ := (E.le_opNorm z).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg z))
    have hEz' : ‖E' z‖ ≤ ε * ‖z‖ := (E'.le_opNorm z).trans (mul_le_mul_of_nonneg_right hE' (norm_nonneg z))
    have h1 : N0 z + E' z - N0 (A0.symm y) = E' z - N0 (A0.symm (E z)) := by
      rw [← hz, map_add]
      abel
    have h2 : ‖N0 (A0.symm (E z))‖ ≤ K * (C * (ε * ‖z‖)) :=
      (N0.le_opNorm _).trans (mul_le_mul hN ((hinv _).trans (mul_le_mul_of_nonneg_left hEz hC)) (norm_nonneg _) hK)
    rw [h1]
    calc ‖E' z - N0 (A0.symm (E z))‖ ≤ ε * ‖z‖ + K * (C * (ε * ‖z‖)) := (norm_sub_le _ _).trans (add_le_add hEz' h2)
      _ = (K * C + 1) * ε * ‖z‖ := by ring
      _ ≤ (K * C + 1) * ε * (2 * C * ‖y‖) := mul_le_mul_of_nonneg_left hzn (by positivity)
      _ = _ := by ring


end Steklov.Realization.Analytic
