module

public import SteklovLean.Realization.Analytic.CatenoidChartOperator
public import SteklovLean.Realization.Analytic.SheetPatchOperator

@[expose] public section

/-! **prop:operator on one sheet.** Let `Y'` be a chart of an actual surface over a reference sheet, compared with the critical catenoid on patches with the error `ε e^{-δt}`. Then
`𝔯² (J_C - J_{Y'})` maps the heights of the sheet to its sources with norm at most `A Y^N ε`, where `Y ≥ 1/|d|`, and `A`, `N` do not depend on the sheet. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface Jets Metric SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_c3d8174d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The scale `λ` changes by a factor on unit intervals. -/
theorem filledDoublingScale_sub_le {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {t t' : ℝ} (h : |t - t'| ≤ 1) :
    |filledDoublingScale d t - filledDoublingScale d t'| ≤ 3 * filledDoublingScale d t * |t - t'| := by
  have h0 := filledDoublingScale_pos_all hd0 hd 0
  have e (t : ℝ) : filledDoublingScale d t = filledDoublingScale d 0 * Real.cosh t := by unfold filledDoublingScale; simp
  have hb (x : ℝ) (hx : x ∈ uIcc t t') : ‖Real.sinh x‖ ≤ 3 * Real.cosh t := by
    have h1 : |x - t| ≤ 1 := (abs_sub_left_of_mem_uIcc hx).trans (by rwa [abs_sub_comm])
    have h2 : |Real.sinh x| ≤ Real.cosh x := by rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
    have h3 : Real.cosh x = Real.cosh t * Real.cosh (x - t) + Real.sinh t * Real.sinh (x - t) := by rw [← Real.cosh_add]; congr 1; ring
    have h4 : |Real.sinh t| ≤ Real.cosh t := by rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
    have h5 : Real.cosh (x - t) + |Real.sinh (x - t)| = Real.exp |x - t| := by rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_add_sinh]
    have h6 : Real.exp |x - t| ≤ 3 := (Real.exp_le_exp.mpr h1).trans (by linarith [Real.exp_one_lt_d9])
    have h7 : Real.sinh t * Real.sinh (x - t) ≤ Real.cosh t * |Real.sinh (x - t)| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
    rw [Real.norm_eq_abs]
    refine h2.trans ?_
    rw [h3]
    nlinarith [Real.cosh_pos t]
  have h1 := (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cosh) (fun x _ => (Real.hasDerivAt_cosh x).hasDerivWithinAt) hb
    (right_mem_uIcc) (left_mem_uIcc)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  rw [e t, e t', ← mul_sub, abs_mul, abs_of_pos h0]
  calc _ ≤ filledDoublingScale d 0 * (3 * Real.cosh t * |t - t'|) := mul_le_mul_of_nonneg_left h1 h0.le
    _ = _ := by ring

namespace ReferenceSheet
variable {α : ℝ≥0}

/-- The scale function `𝔯/λ` of the source space is bounded by a polynomial in `Y`, also relative to the distance to the centres. -/
theorem source_isUpperScale {T : ReferenceSheet} {δ C Λ0 c0 R Kκ r1 K Y : ℝ} (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
    (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) (hR : 0 < R) (hRK : 4 * R * Kκ ≤ 1)
    (hfar : ∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val) (htop : ∀ j, (T.tF j).val + 1 < filledDoublingT T.d + 12)
    (hr : SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ) (hY : 1 / |T.d| ≤ Y) (hr0 : 0 < r1) (hr1 : r1 ≤ 1) (hK : 1 ≤ K)
    (hs : IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯) :
    IsUpperScale (filledDoublingA T.d) (filledDoublingT T.d + 12) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (2 * C * (3 * Real.exp 12 * Y ^ 10) + 2 * K / r1)
      (2 * (3 * Real.exp 12 * Y ^ 10) * Λ0 + 2 * (K + C * (3 * Real.exp 12 * Y ^ 10))) fun p => (T.sourceData R α δ c0 𝔯 h𝔯).ρ (sheetJetPoint (filledDoublingA T.d) p) := by
  have hP := sheetPieces hR hRK hfar htop hr
  have hd0 := T.pole.le
  have hd := T.le_half
  set q := 3 * Real.exp 12 with hq
  have hq1 : 1 ≤ q := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
  have hY1 : 1 ≤ Y := (T.pole.one_le_inv hd).trans hY
  set Lm := q * Y ^ 10 with hLm
  have hLm1 : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le hq1 (one_le_pow₀ hY1)
  have hL (t : ℝ) (h1 : filledDoublingA T.d ≤ t) (h2 : t ≤ filledDoublingT T.d + 12) : filledDoublingScale T.d t ≤ Lm :=
    (filledDoublingScale_truncated_bound T.pole hd h1 h2).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_nonneg.mpr (abs_nonneg _)) hY 10) (by positivity))
  have hτ (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by
    rcases hP.side j with h | h <;> linarith
  have hup := hs.isUpperScale hd0 hd hP.left.le hP.hole_pos hτ (fun j => (hP.top j).le) hC hK hr0 hr1 hΛ0 hLm1 hL
  have e {p : ℝ × ℝ} (hp : filledDoublingA T.d < p.1) : (T.sourceData R α δ c0 𝔯 h𝔯).ρ (sheetJetPoint (filledDoublingA T.d) p) =
      𝔯 (sheetJetPoint (filledDoublingA T.d) p) / filledDoublingScale T.d p.1 := by
    have hfst : (sheetJetPoint (filledDoublingA T.d) p).1.val = p.1 := halfLineRetraction_eq hp.le
    change 𝔯 _ / filledDoublingScale T.d (sheetJetPoint (filledDoublingA T.d) p).1.val = _
    rw [hfst]
  refine ⟨hup.one_le, hup.lip_nonneg, fun p hp => ?_, fun p hp => ?_, fun p hp j => ?_, fun p hp => ?_, fun p hp p' hp' => ?_⟩
  · rw [e hp.1]; exact hup.pos p hp
  · rw [e hp.1]; exact hup.le p hp
  · rw [e hp.1]; exact hup.le_dist p hp j
  · rw [e (hP.left.trans_le hp)]; exact hup.ends p hp
  · rw [e hp.1, e hp'.1]; exact hup.lipschitz p hp p' hp'

/-- **The perturbation of the operator on a reference sheet.** `K0 Y^N0` bounds the constants of the scale function and of the patches. -/
theorem exists_source_of_perturbation (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (T : ReferenceSheet) {R Kκ r1 K Kp Y M ε : ℝ} (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
      (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) {u : ℝ × ℝ → ℝ} {Y' : ℝ × ℝ → ExteriorAmbient},
      0 < R → 4 * R * Kκ ≤ 1 → (∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val) → (∀ j, (T.tF j).val + 1 < filledDoublingT T.d + 12) →
      SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ → 1 / |T.d| ≤ Y → 0 < r1 → r1 ≤ 1 → 1 ≤ K →
      r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 → 1 ≤ Kp → Kp ≤ K1 * Y ^ N0 →
      IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 →
      0 ≤ M → 0 ≤ ε → (∀ p, T.outside R p → RegularAt (filledDoublingA T.d) u p) → (∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) →
      SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ (filledDoublingT T.d + 12) u M →
      (∀ t θ, Y' (t, θ + 2 * Real.pi) = Y' (t, θ)) →
      SheetChartComparison α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingScale T.d)
        (fun p => (T.sourceData R α δ c0 𝔯 h𝔯).ρ (sheetJetPoint (filledDoublingA T.d) p)) Kp ε (fun p => annulusPosition (filledDoublingC T.d) p.1 p.2) Y' →
      ∃ q : (T.sourceData R α δ c0 𝔯 h𝔯).Space, ‖q‖ ≤ A * Y ^ N * ε * M ∧ ∀ p, filledDoublingA T.d < p.1 → T.outside R p →
        (T.sourceData R α δ c0 𝔯 h𝔯).toFun q (sheetJetPoint (filledDoublingA T.d) p) = 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 *
          (filledDoublingNativeGlobalConjugatedJacobi T.pole.le T.le_half u p - chartJacobi Y' u p) := by
  set q := 3 * Real.exp 12 with hq
  have hq1 : 1 ≤ q := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
  set Q := K1 + 2 * q * Λ0 + 2 * (K1 + C * q) with hQ
  set E := Real.exp (14 + 2 * c0) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨128 * K1 * (1 + E) * ((4 * Q) ^ 2 * 217600), N0 + 10 + (10 + N0) * 2, by positivity, ?_⟩
  intro T R Kκ r1 K Kp Y M ε 𝔯 h𝔯 u Y' hR hRK hfar htop hr hY hr0 hr1 hK hrY hKY hKp hKpY hs hM hε hreg hper hb hY' hcomp
  have hP := sheetPieces hR hRK hfar htop hr
  have hd0 := T.pole.le
  have hd := T.le_half
  have hA := filledDoublingA_nonneg hd
  have hY1 : 1 ≤ Y := (T.pole.one_le_inv hd).trans hY
  have hY0 : 0 ≤ Y := by linarith
  have hS0 : 0 ≤ filledDoublingT T.d + 12 := hA.trans hP.left.le
  set Lm := q * Y ^ 10 with hLm
  have hY10 : 1 ≤ Y ^ 10 := one_le_pow₀ hY1
  have hLm1 : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le hq1 hY10
  have hL (t : ℝ) (h1 : filledDoublingA T.d ≤ t) (h2 : t ≤ filledDoublingT T.d + 12) : filledDoublingScale T.d t ≤ Lm :=
    (filledDoublingScale_truncated_bound T.pole hd h1 h2).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_nonneg.mpr (abs_nonneg _)) hY 10) (by positivity))
  have hτ (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by
    rcases hP.side j with h | h <;> linarith
  have hmix := hs.isMixScale hd0 hd hτ (fun j => by linarith [hP.top j]) hC hK hr1 hΛ0 hLm1 hL
  have hopen {p : ℝ × ℝ} (h1 : filledDoublingA T.d < p.1) (h2 : T.outside R p) :
      p ∈ openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) := ⟨h1, h2.2⟩
  have hu : IsSheetHeight α δ (filledDoublingA T.d) (filledDoublingT T.d + 12) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ u M :=
    ⟨fun p hp => (hreg p ⟨hp.1.le, hp.2⟩).interior hp.1, hper, hb⟩
  have hfst {p : ℝ × ℝ} (hp : filledDoublingA T.d < p.1) : (sheetJetPoint (filledDoublingA T.d) p).1.val = p.1 := halfLineRetraction_eq hp.le
  set D := T.sourceData R α δ c0 𝔯 h𝔯 with hD
  have e {p : ℝ × ℝ} (hp : filledDoublingA T.d < p.1) : D.ρ (sheetJetPoint (filledDoublingA T.d) p) =
      𝔯 (sheetJetPoint (filledDoublingA T.d) p) / filledDoublingScale T.d p.1 := by
    change 𝔯 _ / filledDoublingScale T.d (sheetJetPoint (filledDoublingA T.d) p).1.val = _
    rw [hfst hp]
  have hup' := source_isUpperScale (α := α) (δ := δ) (c0 := c0) hC hΛ0 𝔯 h𝔯 hR hRK hfar htop hr hY hr0 hr1 hK hs
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have hΛn : 0 ≤ 2 * Lm * Λ0 + 2 * (K + C * Lm) := hup'.lip_nonneg
  have hpos (P : FilledCylinder (filledDoublingA T.d)) (hp : P ∈ sheetClosedDomain D.τ D.c D.Sh) : 0 < D.ρ P :=
    div_pos (hs.pos hd0 hd hC0 hK0 hP.hole_pos hp) (filledDoublingScale_pos_all hd0 hd _)
  have hcont : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * Lm * Λ0 + 2 * (K + C * Lm), hΛn⟩) fun P hp P' hp' => ?_).continuousOn
    rw [Real.dist_eq]
    exact hmix.lipschitz P P' hp hp'
  have hper0 (t θ : ℝ) : annulusPosition (filledDoublingC T.d) t (θ + 2 * Real.pi) = annulusPosition (filledDoublingC T.d) t θ := by
    simp [annulusPosition, annulusCoordinates]
  obtain ⟨g, hg1, hg2⟩ := exists_source_of_charts (κ := T.κ) (lam := filledDoublingScale T.d) (Y := fun p => annulusPosition (filledDoublingC T.d) p.1 p.2) D hA hα hα1 hM hS0 hδ hδ1 hc0
    hKp hε hP hu hup' hpos hcont (fun t _ => filledDoublingScale_pos_all hd0 hd t) (fun t t' _ _ h => filledDoublingScale_sub_le hd0 hd h) hper0 hY' hcomp
  refine ⟨g, hg1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε) hM), fun p hp hout => ?_⟩
  · have hYN : 1 ≤ Y ^ N0 := one_le_pow₀ hY1
    set Z := Y ^ (10 + N0) with hZ
    have hZ1 : 1 ≤ Z := one_le_pow₀ hY1
    have z10 : Y ^ 10 ≤ Z := pow_le_pow_right₀ hY1 (by omega)
    have zN : Y ^ N0 ≤ Z := pow_le_pow_right₀ hY1 (by omega)
    have hZ0 : 0 ≤ Z := by linarith
    have hLZ : Lm ≤ q * Z := mul_le_mul_of_nonneg_left z10 (by linarith)
    have hKZ : K ≤ K1 * Z := hKY.trans (mul_le_mul_of_nonneg_left zN (by linarith))
    have hKpZ : Kp ≤ K1 * Z := hKpY.trans (mul_le_mul_of_nonneg_left zN (by linarith))
    have b2 : Kp + (2 * Lm * Λ0 + 2 * (K + C * Lm)) ≤ Q * Z := by
      have m1 : C * Lm ≤ C * (q * Z) := mul_le_mul_of_nonneg_left hLZ hC0.le
      have m2 : Lm * Λ0 ≤ q * Z * Λ0 := mul_le_mul_of_nonneg_right hLZ hΛ0
      rw [hQ]
      linarith
    have hx : Real.exp (δ * (filledDoublingT T.d + 12 + 2 * c0)) ≤ E * Y ^ 10 := exp_end_le T.pole hd hδ1 (by linarith) hY
    have b3 : 1 + Real.exp (δ * (filledDoublingT T.d + 12 + 2 * c0)) ≤ (1 + E) * Y ^ 10 := by linarith
    have b0 : 0 ≤ Kp + (2 * Lm * Λ0 + 2 * (K + C * Lm)) := by linarith
    unfold patchAssemblyConstant
    change 128 * Kp * (1 + Real.exp (δ * (filledDoublingT T.d + 12 + 2 * c0))) * _ ≤ _
    calc _ ≤ 128 * (K1 * Y ^ N0) * ((1 + E) * Y ^ 10) * ((4 * (Q * Z)) ^ 2 * 217600) := by
          refine mul_le_mul (mul_le_mul (by linarith) b3 (by positivity) (by positivity)) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
      _ = _ := by rw [hZ, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]; ring
  · rw [hg2 p (hopen hp hout), chartJacobi_annulus hd0 hd ((hreg p hout).interior hp), e hp,
      div_mul_cancel₀ _ (filledDoublingScale_pos_all hd0 hd p.1).ne']
/-- **The same when the charts are compared with every scale function**: the comparison may lose the factor `90` with respect to the bound of the scale function. -/
theorem exists_source_of_scaled_perturbation (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (T : ReferenceSheet) {R Kκ r1 K Y M ε : ℝ} (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
      (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) {u : ℝ × ℝ → ℝ} {Y' : ℝ × ℝ → ExteriorAmbient},
      0 < R → 4 * R * Kκ ≤ 1 → (∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val) → (∀ j, (T.tF j).val + 1 < filledDoublingT T.d + 12) →
      SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ → 1 / |T.d| ≤ Y → 0 < r1 → r1 ≤ 1 → 1 ≤ K →
      r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 →
      IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 →
      0 ≤ M → 0 ≤ ε → (∀ p, T.outside R p → RegularAt (filledDoublingA T.d) u p) → (∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) →
      SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ (filledDoublingT T.d + 12) u M →
      (∀ t θ, Y' (t, θ + 2 * Real.pi) = Y' (t, θ)) →
      (∀ (K' : ℝ) (ρ : ℝ × ℝ → ℝ), 0 < K' → (∀ p ∈ openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF),
          ρ p ≤ K' ∧ ∀ j, ρ p ≤ K' * holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p) →
        SheetChartComparison α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingScale T.d) ρ (90 * K') ε
          (fun p => annulusPosition (filledDoublingC T.d) p.1 p.2) Y') →
      ∃ q : (T.sourceData R α δ c0 𝔯 h𝔯).Space, ‖q‖ ≤ A * Y ^ N * ε * M ∧ ∀ p, filledDoublingA T.d < p.1 → T.outside R p →
        (T.sourceData R α δ c0 𝔯 h𝔯).toFun q (sheetJetPoint (filledDoublingA T.d) p) = 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 *
          (filledDoublingNativeGlobalConjugatedJacobi T.pole.le T.le_half u p - chartJacobi Y' u p) := by
  set q := 3 * Real.exp 12 with hq
  have hq1 : 1 ≤ q := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
  set K2 := 90 * (2 * C * q + 2 * K1 ^ 2) with hK2
  have hCq : 0 ≤ C * q := by positivity
  have hK12 : K1 ≤ K1 ^ 2 := by nlinarith
  have hle : K1 ≤ K2 := by rw [hK2]; linarith
  obtain ⟨A, N, hA, main⟩ := exists_source_of_perturbation (α := α) hα hα1 (10 + 2 * N0) hδ hδ1 hC hΛ0 hc0 (hK1.trans hle)
  refine ⟨A, N, hA, ?_⟩
  intro T R Kκ r1 K Y M ε 𝔯 h𝔯 u Y' hR hRK hfar htop hr hY hr0 hr1 hK hrY hKY hs hM hε hreg hper hb hY' hcomp
  have hY1 : 1 ≤ Y := (T.pole.one_le_inv T.le_half).trans hY
  have hY0 : 0 ≤ Y := by linarith
  have up := source_isUpperScale (α := α) (δ := δ) (c0 := c0) hC hΛ0 𝔯 h𝔯 hR hRK hfar htop hr hY hr0 hr1 hK hs
  have p1 : Y ^ N0 ≤ Y ^ (10 + 2 * N0) := pow_le_pow_right₀ hY1 (by omega)
  have p2 : Y ^ 10 ≤ Y ^ (10 + 2 * N0) := pow_le_pow_right₀ hY1 (by omega)
  have p3 : (Y ^ N0) ^ 2 ≤ Y ^ (10 + 2 * N0) := by rw [← pow_mul]; exact pow_le_pow_right₀ hY1 (by omega)
  have mono : K1 * Y ^ N0 ≤ K2 * Y ^ (10 + 2 * N0) := mul_le_mul hle p1 (by positivity) (by linarith)
  refine main T 𝔯 h𝔯 hR hRK hfar htop hr hY hr0 hr1 hK (hrY.trans mono) (hKY.trans mono) (by linarith [up.one_le]) ?_ hs hM hε hreg hper hb hY'
    (hcomp _ _ (by linarith [up.one_le]) fun p hp => ⟨up.le p hp, up.le_dist p hp⟩)
  have h1 : K / r1 ≤ (K1 * Y ^ N0) * (K1 * Y ^ N0) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hKY hrY (inv_nonneg.mpr hr0.le) (by positivity)
  have h2 : (K1 * Y ^ N0) * (K1 * Y ^ N0) ≤ K1 ^ 2 * Y ^ (10 + 2 * N0) := by
    calc _ = K1 ^ 2 * (Y ^ N0) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p3 (by positivity)
  have h3 : C * q * Y ^ 10 ≤ C * q * Y ^ (10 + 2 * N0) := mul_le_mul_of_nonneg_left p2 hCq
  calc 90 * (2 * C * (q * Y ^ 10) + 2 * K / r1) = 90 * (2 * (C * q * Y ^ 10) + 2 * (K / r1)) := by ring
    _ ≤ 90 * (2 * (C * q * Y ^ (10 + 2 * N0)) + 2 * (K1 ^ 2 * Y ^ (10 + 2 * N0))) := by linarith
    _ = _ := by rw [hK2]; ring
end ReferenceSheet


end Steklov.Realization.Analytic
