module

public import SteklovLean.Realization.Analytic.PregluingScale
public import SteklovLean.Realization.Analytic.StackingSheet

@[expose] public section

/-! lem:sheet for the stacking, particular solutions: for every scale function `𝔯` with the properties of def:pregluing and every
normalized source on a sheet with half holes only, at `d = -7/25`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_ec915627_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1600000 in
/-- **lem:sheet, particular solutions for the sheets of the stacking** (`d = -7/25`, `β` half holes with gap at least `gap`). `𝔯` has
the properties `IsPregluingSheetScale`, whose bound `K` is at most a power of `Y = 1 + |log R|`; `q` is a normalized source of norm
at most `M` on patches of size `c₀ 𝔯`. The field `u` solves `𝔯² 𝓛 u = q` outside the holes, and its value and conormal traces on all
cuts and its height norm are at most `B Yⁿ M`. The constants do not depend on `R` and on the positions of the centres. -/
theorem stacking_sheet_particular {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) (β : ℕ) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ (e N0 : ℕ) {C K1 Λ0 c0 : ℝ}, 1 ≤ C → 1 ≤ K1 → 0 ≤ Λ0 → 0 < c0 →
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 ≤ B ∧ 0 < R0 ∧ R0 < 1 ∧
      ∀ θH : Fin β → ℝ, (∀ i j, i ≠ j → gap ≤ dist (θH i : AddCircle (2 * Real.pi)) (θH j : AddCircle (2 * Real.pi))) →
      ∀ {R : ℝ}, 0 < R → R ≤ R0 → ∀ (tF : Fin 0 → Ici (filledDoublingA (-(7 / 25)))) (θF : Fin 0 → ℝ) {r1 K M : ℝ}, r1 ≤ 1 → 1 ≤ K →
      K ≤ K1 * (1 + |Real.log R|) ^ N0 → 0 ≤ M → ∀ 𝔯 q : FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ,
      IsPregluingSheetScale (-(7 / 25)) (mixHeight (-(7 / 25)) fun j => (tF j).val) (mixAngle θF θH)
        (fun j => R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j))
        (filledDoublingT (-(7 / 25)) + 12) C K r1 Λ0 𝔯 →
      IsMixNormalizedSource α δ (mixHeight (-(7 / 25)) fun j => (tF j).val) (mixAngle θF θH)
        (fun j => R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j)) c0 M
        (fun p => 𝔯 p / filledDoublingScale (-(7 / 25)) p.1.val) q →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
      ∃ u : ℝ × ℝ → ℝ,
        IsPuncturedField filledPole_stacking.le (by norm_num) (mixHeight (-(7 / 25)) fun j => (tF j).val) (mixAngle θF θH)
          (fun j => R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j)) u
          (fun y => q (sheetJetPoint (filledDoublingA (-(7 / 25))) y) / (𝔯 (sheetJetPoint (filledDoublingA (-(7 / 25))) y) /
            filledDoublingScale (-(7 / 25)) (sheetJetPoint (filledDoublingA (-(7 / 25))) y).1.val) ^ 2) ∧
        (∀ p : ℝ × ℝ, filledDoublingA (-(7 / 25)) < p.1 →
          (∀ j, R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) <
            holeDist (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) (mixAngle θF θH j) p) →
          𝔯 (sheetJetPoint (filledDoublingA (-(7 / 25))) p) ^ 2 *
            filledDoublingNativeGlobalConjugatedJacobi filledPole_stacking.le (by norm_num) u p =
              q (sheetJetPoint (filledDoublingA (-(7 / 25))) p)) ∧
        (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA (-(7 / 25))) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j)
          (mixAngle θF θH j) σ (R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j)) u) ∧
        (∀ j x, RayDifferentiable (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) (mixAngle θF θH j) R (mixArg j x) u) ∧
        (∀ j, MixTraces α (-(7 / 25)) R (fun j => (tF j).val) θF θH j u (fun _ => 0) (fun _ => 0)
          (B * (1 + |Real.log R|) ^ n * M)) ∧
        SheetHeightRadii (mixHeight (-(7 / 25)) fun j => (tF j).val) (mixAngle θF θH)
          (fun j => R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j))
          (fun j => stripRadius (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) k) (B * (1 + |Real.log R|) ^ n) ∧
        SheetHeightBound α δ (filledDoublingA (-(7 / 25))) (mixHeight (-(7 / 25)) fun j => (tF j).val) (mixAngle θF θH)
          (fun j => R / filledDoublingScale (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j))
          (fun j => stripRadius (-(7 / 25)) (mixHeight (-(7 / 25)) (fun j => (tF j).val) j) k)
          (filledDoublingT (-(7 / 25)) + 12) u (B * (1 + |Real.log R|) ^ n * M) := by
  have hd : (-(7 / 25) : ℝ) ≤ 1 / 2 := by norm_num
  have hp := filledPole_stacking
  have hg : 0 < min 1 gap := lt_min one_pos hgap
  have hg1 : min 1 gap ≤ 1 := min_le_left _ _
  obtain ⟨Bs, ns, hBs, h⟩ := mixed_sheet_particular hα hα1 hδ hδ1 hg hg1 (show (1 : ℝ) ≤ 4 by norm_num)
  have h4g : 0 ≤ 4 / min 1 gap := (div_pos (by norm_num) hg).le
  refine ⟨Bs + 4 / min 1 gap, ns, by linarith, fun {E} hE e N0 {C K1 Λ0 c0} hC hK1 hΛ0 hc0 => ?_⟩
  obtain ⟨B, n, hB, h⟩ := h hE e
  obtain ⟨r1, hr1, habs⟩ := exists_radius_log_absorb (A := 3 * Real.exp 1 * 4 ^ 10) (ε := min 1 gap / 64) (by positivity)
    (by positivity)
  obtain ⟨r2, hr2, habs2⟩ := exists_radius_log_pow_absorb (2 * (3 * Real.exp 1 * 4 ^ 10 * E)) (10 + e)
    (ε := 1 / 2) (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * Real.exp 12 * (1 / |(-(7 / 25) : ℝ)|) ^ 10 := ⟨_, rfl⟩
  have hinv : 1 ≤ 1 / |(-(7 / 25) : ℝ)| := by
    rw [abs_neg, abs_of_pos (by norm_num)]
    norm_num
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
    have h2 := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hinv (n := 10))
    rw [hQ, mul_assoc]
    linarith
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = (2 * C + K1) * Q + (2 * Q * Λ0 + 2 * (K1 + C * Q)) := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = (11 + 12 / c0) * A0 ^ 4 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = 3 * Real.exp 1 * 4 ^ 10 * E := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = B * (1 + (0 + β : ℕ)) ^ 2 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨V * X + W, n + 74 + 4 * N0 + (10 + e), min (r1 / 2) (min (r2 / 2) (1 / 2)), by positivity, by positivity,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num), ?_⟩
  intro θH hang R hR hRR tF θF ρ1 K M hρ1 hK hKK hM 𝔯 q h𝔯 hq k hk1 hk2
  have s1 : R < r1 := by linarith [hRR.trans (min_le_left _ _)]
  have s2 : R < r2 := by linarith [hRR.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hG : SheetGeometry (min 1 gap) (-(7 / 25)) tF θF θH := halfSheetGeometry hgap hang
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hdY : 1 / |(-(7 / 25) : ℝ)| ≤ 4 * (1 + |Real.log R|) := by
    rw [abs_neg, abs_of_pos (by norm_num)]
    linarith
  have hAT := doublingA_le_T hp hd
  have hτa (j) : filledDoublingA (-(7 / 25)) ≤ mixHeight (-(7 / 25)) (fun j => (tF j).val) (κH := Fin β) j := by
    match j with
    | .inl j => exact j.elim0
    | .inr j => exact le_rfl
  have hτS (j) : mixHeight (-(7 / 25)) (fun j => (tF j).val) (κH := Fin β) j ≤ filledDoublingT (-(7 / 25)) + 12 := by
    match j with
    | .inl j => exact j.elim0
    | .inr j =>
      change filledDoublingA (-(7 / 25)) ≤ _
      linarith
  have hscale := h𝔯.isMixScale hp.le hd hτa hτS hC hK hρ1 hΛ0 hQ1 fun t h1 h2 =>
    (filledDoublingScale_truncated_bound hp hd h1 h2).2.trans_eq hQ.symm
  have hκ : 1 ≤ (2 * C + K) * Q := one_le_mul_of_one_le_of_one_le (by linarith) hQ1
  have hΛ : 0 ≤ 2 * Q * Λ0 + 2 * (K + C * Q) := by positivity
  have hsrc := hq.isMixSource hscale hα hα1.le hδ.le hδ1.le hκ hΛ hc0 hM
  generalize hYd : 1 + |Real.log R| = Y at *
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hYN : 1 ≤ Y ^ N0 := one_le_pow₀ hY
  have b1 : (2 * C + K) * Q ≤ (2 * C + K1) * Q * Y ^ N0 := by
    have h1 : 2 * C + K ≤ (2 * C + K1) * Y ^ N0 := by
      have := le_mul_of_one_le_right (by linarith : 0 ≤ 2 * C) hYN
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans_eq (by ring)
  have b2 : 2 * Q * Λ0 + 2 * (K + C * Q) ≤ (2 * Q * Λ0 + 2 * (K1 + C * Q)) * Y ^ N0 := by
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * Q * Λ0 + 2 * (C * Q)) hYN
    linarith
  have a1 : 0 ≤ (2 * C + K1) * Q * Y ^ N0 := by positivity
  have a2 : 0 ≤ (2 * Q * Λ0 + 2 * (K1 + C * Q)) * Y ^ N0 := by positivity
  have hAe : A0 * Y ^ N0 = (2 * C + K1) * Q * Y ^ N0 + (2 * Q * Λ0 + 2 * (K1 + C * Q)) * Y ^ N0 := by rw [hA0, add_mul]
  have hconst := normalizedSourceConstant_le (A := A0 * Y ^ N0) hκ (by linarith) hΛ (by linarith) hc0
  have hnn : 0 ≤ normalizedSourceConstant ((2 * C + K) * Q) (2 * Q * Λ0 + 2 * (K + C * Q)) c0 := by
    have : 0 ≤ (2 * C + K) * Q := by linarith
    unfold normalizedSourceConstant
    positivity
  generalize normalizedSourceConstant ((2 * C + K) * Q) (2 * Q * Λ0 + 2 * (K + C * Q)) c0 = Z at *
  have hZ : Z ≤ X * Y ^ (4 * N0) := hconst.trans_eq (by rw [hX, mul_pow, ← pow_mul, mul_comm N0 4]; ring)
  have hrate {m : ℕ} (hm : m ≤ n + 74) : V * Y ^ m * (Z * M) ≤ (V * X + W) * Y ^ (n + 74 + 4 * N0 + (10 + e)) * M := by
    have h1 : Y ^ m * Z ≤ Y ^ (n + 74) * (X * Y ^ (4 * N0)) := mul_le_mul (pow_le_pow_right₀ hY hm) hZ hnn (by positivity)
    calc _ = V * (Y ^ m * Z) * M := by ring
      _ ≤ V * (Y ^ (n + 74) * (X * Y ^ (4 * N0))) * M := by gcongr
      _ = V * X * Y ^ (n + 74 + 4 * N0) * M := by rw [pow_add]; ring
      _ ≤ (V * X + W) * Y ^ (n + 74 + 4 * N0 + (10 + e)) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right hW0) (pow_le_pow_right₀ hY (by omega)) (by positivity)
            (by positivity)) hM
  have hYs : 1 ≤ Y ^ ns := one_le_pow₀ hY
  have hks : Bs * Y ^ ns ≤ Real.exp (5 * k) := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hk1
  have hkg : 4 / min 1 gap ≤ Real.exp (5 * k) :=
    (le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hYs)).trans hk1
  have hab := habs R hR s1
  have hab2 := habs2 R hR s2
  subst hYd
  have hrad := hG.stripRadii hp hd hg hg1 (by norm_num) hR hdY hkg hk2 hab2
  have hres := h hp hd tF θF θH hG hR hab hdY (mul_nonneg hnn hM) _ hsrc k hks hk2
  rw [← hV] at hres
  refine hres.imp fun u hu => ⟨hu.1, fun p hp' hout => ?_, hu.2.1, hu.2.2.1, fun j => (hu.2.2.2.1 j).mono (hrate (by omega)),
      ⟨hrad.above, hrad.le_one, hrad.disjoint, fun j => (hrad.inv_le j).trans ?_⟩, hu.2.2.2.2.mono (hrate (by omega))⟩
  · have h1 := hu.1.equation p hp' hout
    have h2 := mixScale_pos hscale (by linarith) (fun j => mix_radius_pos (tF := tF) hp hd hR j)
      (p := sheetJetPoint (filledDoublingA (-(7 / 25))) p)
      fun j => by rw [centreDist_sheetJetPoint _ _ hp'.le]; exact (hout j).le
    have ht : (sheetJetPoint (filledDoublingA (-(7 / 25))) p).1.val = p.1 := halfLineRetraction_eq hp'.le
    have hl := filledDoublingScale_pos_all hp.le hd p.1
    beta_reduce at h1 h2
    rw [ht] at h1 h2
    have h3 := (eq_div_iff (pow_pos h2 2).ne').mp h1
    rw [← h3]
    field_simp
  · rw [← hW]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (pow_le_pow_right₀ hY (by omega)) (by positivity) (by positivity)


end Steklov.Realization.Analytic
