module

public import SteklovLean.Realization.Analytic.HalfCorrectionCompactBound
public import SteklovLean.Realization.Analytic.HoleGlobalStripRatePolynomial

@[expose] public section

/-! For lem:lift: choice of the parameters `k`, `T`, `K` of the estimates for the correction of the canonical
half-centre lift. If `1/|d| ≤ C (1 + |log R|)`, all of them are bounded by a fixed power of `1 + |log R|`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

section
variable {α : ℝ≥0} {δ L C d R N Y : ℝ}

/-- The gradient constant at heights up to `T_d + L + 2`. -/
theorem gradient_constant_le (hα : 0 < (α : ℝ)) (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hY : 1 ≤ Y) (hdY : 1 / |d| ≤ C * Y) (hN : 0 ≤ N) {u : ℝ}
    (hu : u ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2)) :
    4 * holeGlobalNativeStripLogRateConstant α δ L d (filledDoublingA d) u N * Y ^ 2 ≤
      4 * stripRatePolynomialConstant α δ L * (10 * C + L + 4) * C ^ 41 * Y ^ 44 * N := by
  have hX : 1 ≤ 1 / |d| := hd0.one_le_inv hd
  have hlog : Real.log (1 / d) ≤ C * Y :=
    (log_one_div_abs d).symm.le.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hlog0 : 0 ≤ Real.log (1 / d) := hd0.log_nonneg hd
  have hSP : 0 ≤ stripRatePolynomialConstant α δ L := by
    have h1 := holeResidualCorrectionRatePolynomialConstant_nonneg hα L
    have h2 := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
    have h3 := holeResidualSharpCompactConstant_nonneg hα
    have h4 := filledOmegaC2JetBound_nonneg
    unfold stripRatePolynomialConstant
    exact add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) h2) h3)
  have hu1 := hu.1
  have hu2 := hu.2
  unfold filledDoublingT at hu2
  have h1 := holeGlobalNativeStripLogRateConstant_le_pow (b := u) hα hδ hδ1 hd0 hd
    (le_refl (filledDoublingA d)) (by unfold filledDoublingT; linarith : filledDoublingA d ≤ filledDoublingT d + L) hN
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg (by linarith)] at h1
  have h2 : 1 + (u + 1 - filledDoublingA d) ≤ (10 * C + L + 4) * Y := by nlinarith
  have h3 : (1 / |d|) ^ 41 ≤ (C * Y) ^ 41 := pow_le_pow_left₀ (by positivity) hdY 41
  have hu3 : 0 ≤ 1 + (u + 1 - filledDoublingA d) := by linarith
  calc _ ≤ 4 * (stripRatePolynomialConstant α δ L * ((10 * C + L + 4) * Y) * (C * Y) ^ 41 * N) * Y ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)) (sq_nonneg Y)
        gcongr
    _ = _ := by ring

/-- The crude norm of the correction. -/
theorem crude_norm_le (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hd0 : FilledPole d)
    (hdY : 1 / |d| ≤ C * Y) (hR : 0 < R) (hR1 : R ≤ 1) (hN : 0 ≤ N) :
    129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
      ((holeResidualSharpCompactConstant α / R) * N) / R ^ (α : ℝ))) ≤
      129600 * 128 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
        holeResidualSharpCompactConstant α * C ^ 41 * Y ^ 41 * (R ^ 2)⁻¹ * N := by
  have hF := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hΩ := filledOmegaC2JetBound_nonneg
  have hRα : 0 < R ^ (α : ℝ) := Real.rpow_pos_of_pos hR _
  have h1 : (R ^ (α : ℝ))⁻¹ ≤ R⁻¹ := by
    refine inv_anti₀ hR ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hR.le hR1 α.coe_nonneg hα1.le
  have h3 : (1 / |d|) ^ 41 ≤ (C * Y) ^ 41 := pow_le_pow_left₀ (by positivity) hdY 41
  calc _ = 129600 * 128 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
        holeResidualSharpCompactConstant α * N * R⁻¹ * ((1 / |d|) ^ 41 * (R ^ (α : ℝ))⁻¹) := by
          field_simp
    _ ≤ 129600 * 128 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
        holeResidualSharpCompactConstant α * N * R⁻¹ * ((C * Y) ^ 41 * R⁻¹) := by
          have := hN
          have hCY : 0 ≤ C * Y := (by positivity : 0 ≤ 1 / |d|).trans hdY
          gcongr
    _ = _ := by field_simp

/-- The source at distance `ρ = e^{-5k}/6` from the centre. -/
theorem far_source_le (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hL : 0 ≤ L) (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hdY : 1 / |d| ≤ C * Y) (hR : 0 < R) (hR1 : R ≤ 1) (hN : 0 ≤ N) (k : ℕ) {E : ℝ} (hE : Real.exp (5 * k) ≤ E) :
    41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
      ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N /
        ((Real.exp (-(5 * k)) / 6) ^ 2 * (Real.exp (-(5 * k)) / 6) ^ (α : ℝ)))) ≤
      41472 * (3 * Real.exp (L + 2)) ^ 2 *
        (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 216 * C ^ 20 * Y ^ 20 *
          E ^ 3 * N := by
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hG := holeGlobalMetricResidualConstant_nonneg hα
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog0 : 0 ≤ Real.log (1 / d) := hd0.log_nonneg hd
  have hT : filledDoublingA d ≤ filledDoublingT d + L + 2 := by unfold filledDoublingT; linarith
  have hs := (filledDoublingScale_truncated_bound (L := L + 2) hd0 hd hT (by linarith)).2
  have hs0 : 0 ≤ filledDoublingScale d (filledDoublingT d + L + 2) := (filledDoublingScale_pos hd0.le hd hT).le
  have hs' : filledDoublingScale d (filledDoublingT d + L + 2) ≤ 3 * Real.exp (L + 2) * (C * Y) ^ 10 :=
    hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdY 10) (by positivity))
  set ρ := Real.exp (-(5 * k)) / 6 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    have : Real.exp (-(5 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hρdef]; linarith
  have hρα : ρ ≤ ρ ^ (α : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hρ.le hρ1 α.coe_nonneg hα1.le
  have hρ3 : (ρ ^ 2 * ρ ^ (α : ℝ))⁻¹ ≤ 216 * E ^ 3 := by
    have h1 : ρ⁻¹ = 6 * Real.exp (5 * k) := by
      rw [hρdef, inv_div, Real.exp_neg, div_inv_eq_mul]
    calc (ρ ^ 2 * ρ ^ (α : ℝ))⁻¹ ≤ (ρ ^ 2 * ρ)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          gcongr
      _ = ρ⁻¹ ^ 3 := by rw [← pow_succ, inv_pow]
      _ = 216 * Real.exp (5 * k) ^ 3 := by rw [h1]; ring
      _ ≤ _ := by gcongr
  have hE0 : 0 ≤ E := (Real.exp_pos _).le.trans hE
  rw [div_eq_mul_inv]
  calc _ ≤ 41472 * ((3 * Real.exp (L + 2) * (C * Y) ^ 10) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 1 * N * (216 * E ^ 3))) := by
          have := hN
          gcongr
    _ = _ := by ring

end

/-- The constant in the bound of `e^{5k}`. -/
def stripCountConstant (α B : ℝ) : ℝ := (Real.exp 1 * (B + 44) ^ ⌈1 / Real.log α⁻¹⌉₊) ^ 5

theorem one_le_stripCountConstant (α : ℝ) {B : ℝ} (hB : 1 ≤ B) : 1 ≤ stripCountConstant α B :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ (by linarith)))

/-- Number of excluded strips for a ratio `X = B Y^{41} R^{-2}`, `Y = 1 + |log R|`. -/
theorem exists_strip_count {α B R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hB : 1 ≤ B) (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ k : ℕ, 1 ≤ B * (1 + |Real.log R|) ^ 41 * (R ^ 2)⁻¹ ∧
      α ^ k * Real.log (B * (1 + |Real.log R|) ^ 41 * (R ^ 2)⁻¹) ≤ 1 ∧
      Real.exp (5 * k) ≤ stripCountConstant α B * (1 + |Real.log R|) ^ (5 * ⌈1 / Real.log α⁻¹⌉₊) := by
  set Y := 1 + |Real.log R| with hYdef
  have hY : 1 ≤ Y := by have := abs_nonneg (Real.log R); linarith
  set X := B * Y ^ 41 * (R ^ 2)⁻¹ with hX
  have hR2 : 1 ≤ (R ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hR.le hR1)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hY)) hR2
  have hlogX : 1 + Real.log X ≤ (B + 44) * Y := by
    have h1 : Real.log X = Real.log B + 41 * Real.log Y - 2 * Real.log R := by
      rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_inv, Real.log_pow]
      push_cast; ring
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < B)
    have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < Y)
    have h4 := neg_abs_le (Real.log R)
    have h5 : B ≤ B * Y := le_mul_of_one_le_right (by linarith) hY
    rw [h1]; linarith
  obtain ⟨k, hk1, hk2⟩ := exists_excluded_strips hα hα1 hX1
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  refine ⟨k, hX1, hk1, ?_⟩
  set m := ⌈1 / Real.log α⁻¹⌉₊ with hm
  have h1 : (1 + Real.log X) ^ (1 / Real.log α⁻¹) ≤ ((B + 44) * Y) ^ m := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)).trans
      (Real.rpow_le_rpow (by linarith) hlogX (Nat.cast_nonneg _))
  have h2 := hk2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le)
  calc Real.exp (5 * k) = Real.exp k ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (Real.exp 1 * ((B + 44) * Y) ^ m) ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le h2 5
    _ = _ := by unfold stripCountConstant; rw [← hm, mul_pow (B + 44)]; ring

/-- The choice of `k`, `T`, `K` for abstract data: a gradient bound `B₁ Y^{44} N`, a crude norm
`Kc ≤ B₂ Y^{41} R^{-2} N` and a source `src k` growing like `e^{15k}`. -/
theorem exists_abstract_parameters {α B1 B2 B5 R N Kc : ℝ} (hα : 0 < α) (hα1 : α < 1) (hB1 : 1 ≤ B1)
    (hB2 : 1 ≤ B2) (hB5 : 0 ≤ B5) (hR : 0 < R) (hR1 : R ≤ 1) (hN : 0 < N) (src : ℕ → ℝ)
    (hKc : Kc ≤ B2 * (1 + |Real.log R|) ^ 41 * (R ^ 2)⁻¹ * N)
    (hsrc : ∀ (k : ℕ) (E : ℝ), Real.exp (5 * k) ≤ E → src k ≤ B5 * (1 + |Real.log R|) ^ 20 * E ^ 3 * N) :
    ∃ (k : ℕ) (T K : ℝ), 0 < T ∧ T ≤ K ∧ α ^ k * Real.log (K / T) ≤ 1 ∧
      B1 * (1 + |Real.log R|) ^ 44 * N ≤ T ∧ src k ≤ T ∧ Kc ≤ K ∧
      Real.exp (5 * k) ≤ stripCountConstant α B2 * (1 + |Real.log R|) ^ (5 * ⌈1 / Real.log α⁻¹⌉₊) ∧
      T ≤ (B1 + B5 * stripCountConstant α B2 ^ 3) *
        (1 + |Real.log R|) ^ (44 + 15 * ⌈1 / Real.log α⁻¹⌉₊) * N := by
  obtain ⟨k, hX1, hk1, hek⟩ := exists_strip_count hα hα1 hB2 hR hR1
  have hB3 := one_le_stripCountConstant α hB2
  set Y := 1 + |Real.log R| with hYdef
  have hY : 1 ≤ Y := by have := abs_nonneg (Real.log R); linarith
  set m := ⌈1 / Real.log α⁻¹⌉₊
  set B3 := stripCountConstant α B2
  set X := B2 * Y ^ 41 * (R ^ 2)⁻¹ with hX
  have hY44 : 1 ≤ Y ^ 44 := one_le_pow₀ hY
  have h1 : 0 ≤ B1 * Y ^ 44 * N := by positivity
  have h2 : 0 ≤ B5 * B3 ^ 3 * Y ^ (20 + 15 * m) * N := by positivity
  have hNT : N ≤ B1 * Y ^ 44 * N + B5 * B3 ^ 3 * Y ^ (20 + 15 * m) * N := by
    have : N ≤ B1 * Y ^ 44 * N := le_mul_of_one_le_left hN.le (one_le_mul_of_one_le_of_one_le hB1 hY44)
    linarith
  have hsk : src k ≤ B5 * B3 ^ 3 * Y ^ (20 + 15 * m) * N :=
    (hsrc k _ hek).trans_eq (by ring)
  have hYn {j : ℕ} (hj : j ≤ 44 + 15 * m) : Y ^ j ≤ Y ^ (44 + 15 * m) := pow_le_pow_right₀ hY hj
  have hup : B1 * Y ^ 44 * N + B5 * B3 ^ 3 * Y ^ (20 + 15 * m) * N ≤
      (B1 + B5 * B3 ^ 3) * Y ^ (44 + 15 * m) * N := by
    have e1 : B1 * Y ^ 44 ≤ B1 * Y ^ (44 + 15 * m) := mul_le_mul_of_nonneg_left (hYn (by omega)) (by linarith)
    have e2 : B5 * B3 ^ 3 * Y ^ (20 + 15 * m) ≤ B5 * B3 ^ 3 * Y ^ (44 + 15 * m) :=
      mul_le_mul_of_nonneg_left (hYn (by omega)) (by positivity)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = B1 * Y ^ 44 * N + B5 * B3 ^ 3 * Y ^ (20 + 15 * m) * N := ⟨_, rfl⟩
  rw [← hT] at hNT hup
  have hT0 : 0 < T := hN.trans_le hNT
  have hKX : Kc ≤ X * T := hKc.trans (mul_le_mul_of_nonneg_left hNT (by linarith))
  have hKT : max Kc T / T ≤ X := by
    rw [div_le_iff₀ hT0]
    exact max_le hKX (le_mul_of_one_le_left hT0.le hX1)
  have hlog : Real.log (max Kc T / T) ≤ Real.log X :=
    Real.log_le_log (div_pos (lt_max_of_lt_right hT0) hT0) hKT
  exact ⟨k, T, max Kc T, hT0, le_max_right _ _,
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans hk1, by linarith, by linarith, le_max_left _ _,
    hek, hup⟩

/-- **Choice of the parameters.** -/
theorem exists_lift_parameters {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R N : ℝ}, FilledPole d → d ≤ 1 / 2 → 0 < R → R ≤ 1 →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 < N →
      ∃ (k : ℕ) (T K : ℝ), 0 < T ∧ T ≤ K ∧ (α : ℝ) ^ k * Real.log (K / T) ≤ 1 ∧
        (∀ u ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2),
          4 * holeGlobalNativeStripLogRateConstant α δ L d (filledDoublingA d) u N *
            (1 + |Real.log R|) ^ 2 ≤ T) ∧
        8064 * ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N) ≤ T ∧
        41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
          ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N /
            ((Real.exp (-(5 * k)) / 6) ^ 2 * (Real.exp (-(5 * k)) / 6) ^ (α : ℝ)))) ≤ T ∧
        129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
          ((holeResidualSharpCompactConstant α / R) * N) / R ^ (α : ℝ))) ≤ K ∧
        Real.exp (5 * k) ≤ B * (1 + |Real.log R|) ^ n ∧ T ≤ B * (1 + |Real.log R|) ^ n * N := by
  have hF := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hG := holeGlobalMetricResidualConstant_nonneg hα
  have hΩ := filledOmegaC2JetBound_nonneg
  have hSP : 0 ≤ stripRatePolynomialConstant α δ L := by
    have h1 := holeResidualCorrectionRatePolynomialConstant_nonneg hα L
    unfold stripRatePolynomialConstant
    exact add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) hF) hS)
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨Bg, hBg⟩ : ∃ x, x = 4 * stripRatePolynomialConstant α δ L * (10 * C + L + 4) * C ^ 41 := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ x, x = 129600 * 128 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
    holeResidualSharpCompactConstant α * C ^ 41 := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ x, x = 41472 * (3 * Real.exp (L + 2)) ^ 2 *
    (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 216 * C ^ 20 := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ x, x = holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α := ⟨_, rfl⟩
  have hBg0 : 0 ≤ Bg := by rw [hBg]; positivity
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  have hS0 : 0 ≤ S := by rw [hSdef]; exact add_nonneg hS hG
  have hB1 : 1 ≤ Bg + 8064 * S + 1 := by linarith
  have hB2 : 1 ≤ Bc + 1 := by linarith
  have hB3 := one_le_stripCountConstant (α : ℝ) hB2
  refine ⟨Bg + 8064 * S + 1 + Bs * stripCountConstant α (Bc + 1) ^ 3 + stripCountConstant α (Bc + 1),
    44 + 15 * ⌈1 / Real.log (α : ℝ)⁻¹⌉₊, by have : 0 ≤ Bs * stripCountConstant α (Bc + 1) ^ 3 := by positivity
                                            linarith, ?_⟩
  intro d R N hd0 hd hR hR1 hdY hN
  have hY : 1 ≤ 1 + |Real.log R| := by have := abs_nonneg (Real.log R); linarith
  have hY0 : 0 ≤ 1 + |Real.log R| := by linarith
  have hcrude := crude_norm_le (L := L) hα hα1 hδ hδ1 hd0 hdY hR hR1 hN.le
  rw [← hBc] at hcrude
  have hgrad (u : ℝ) (hu : u ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2)) :=
    gradient_constant_le hα hδ hδ1 hL hC hd0 hd hY hdY hN.le hu
  rw [← hBg] at hgrad
  have hfar (k : ℕ) (E : ℝ) (hE : Real.exp (5 * k) ≤ E) := far_source_le hα hα1 hL hd0 hd hdY hR hR1 hN.le k hE
  rw [← hBs] at hfar
  obtain ⟨k, T, K, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_abstract_parameters hα hα1 hB1 hB2 hBs0 hR hR1 hN
    (fun k => 41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
      ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N /
        ((Real.exp (-(5 * k)) / 6) ^ 2 * (Real.exp (-(5 * k)) / 6) ^ (α : ℝ)))))
    (hcrude.trans (by gcongr; linarith)) hfar
  have hY44 : 1 ≤ (1 + |Real.log R|) ^ 44 := one_le_pow₀ hY
  have hBig {b : ℝ} (hb : b ≤ Bg + 8064 * S + 1) :
      b * (1 + |Real.log R|) ^ 44 * N ≤ T :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) hN.le).trans h4
  have hYm : (1 + |Real.log R|) ^ (5 * ⌈1 / Real.log (α : ℝ)⁻¹⌉₊) ≤
      (1 + |Real.log R|) ^ (44 + 15 * ⌈1 / Real.log (α : ℝ)⁻¹⌉₊) := pow_le_pow_right₀ hY (by omega)
  refine ⟨k, T, K, h1, h2, h3, fun u hu => (hgrad u hu).trans (hBig (by linarith)), ?_, h5, h6, ?_, ?_⟩
  · rw [← hSdef]
    refine le_trans ?_ (hBig (b := 8064 * S) (by linarith))
    calc 8064 * (S * R * N) = 8064 * S * R * N := by ring
      _ ≤ 8064 * S * (1 + |Real.log R|) ^ 44 * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR1.trans hY44) (by linarith)) hN.le
  · refine h7.trans (mul_le_mul ?_ hYm (by positivity) ?_)
    · have : 0 ≤ Bs * stripCountConstant α (Bc + 1) ^ 3 := by positivity
      linarith
    · have : 0 ≤ Bs * stripCountConstant α (Bc + 1) ^ 3 := by positivity
      linarith
  · refine h8.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hN.le)
    linarith


end Steklov.Realization.Analytic
