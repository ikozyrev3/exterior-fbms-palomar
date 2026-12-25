module

public import SteklovLean.Realization.Analytic.HalfCorrectionParameters

@[expose] public section

/-! For lem:lift, full centres `(t₁, θ₀)`: choice of the parameters `n`, `T`, `K` of the estimates for the correction.
The scale `κ = max 1 k(t₁)` is at most a power of `1/|d|`, so with `1/|d| ≤ C (1 + |log R|)` all quantities are bounded by
one power of `1 + |log R|`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

/-- `κ = max 1 k(t)`. -/
def centreScale (d t : ℝ) : ℝ := max 1 (filledDoublingScale d t)

theorem one_le_centreScale (d t : ℝ) : 1 ≤ centreScale d t := le_max_left _ _

theorem scale_le_centreScale (d t : ℝ) : filledDoublingScale d t ≤ centreScale d t := le_max_right _ _

theorem centreScale_le {d t L C Y : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hL : 0 ≤ L) (hC : 1 ≤ C) (hY : 1 ≤ Y)
    (hdY : 1 / |d| ≤ C * Y) (ht0 : filledDoublingA d ≤ t) (ht : t ≤ filledDoublingT d + L) :
    centreScale d t ≤ 3 * Real.exp L * (C * Y) ^ 10 := by
  have h1 : 1 ≤ (C * Y) ^ 10 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC hY)
  have h2 : 1 ≤ 3 * Real.exp L := by linarith [Real.one_le_exp hL]
  exact max_le (one_le_mul_of_one_le_of_one_le h2 h1)
    ((filledDoublingScale_truncated_bound hd0 hd ht0 ht).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdY 10) (by positivity)))

/-- The radius of the first excluded disk: `e^{-x₁}/6` with `x₁ = log κ + 5n`. -/
theorem exp_centre_radius {κ : ℝ} (hκ : 1 ≤ κ) (k : ℕ) :
    Real.exp (-(Real.log κ + 5 * k)) / 6 = Real.exp (-(5 * k)) / (6 * κ) := by
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log κ), Real.exp_log (by linarith)]
  field_simp

section
variable {α : ℝ≥0} {δ L C d t R N Y : ℝ}

/-- The gradient constant at heights up to `T_d + L + 2`, for a centre at height `t ≤ T_d + L`. -/
theorem gradient_constant_le_full (hα : 0 < (α : ℝ)) (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hY : 1 ≤ Y) (hdY : 1 / |d| ≤ C * Y) (hN : 0 ≤ N)
    (ht0 : filledDoublingA d ≤ t) (ht : t ≤ filledDoublingT d + L) {u : ℝ}
    (hu : u ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2)) :
    4 * holeGlobalNativeStripLogRateConstant α δ L d t u N * Y ^ 2 ≤
      8 * stripRatePolynomialConstant α δ L * (10 * C + L + 4) * C ^ 41 * Y ^ 44 * N := by
  have hX : 1 ≤ 1 / |d| := hd0.one_le_inv hd
  have hlog : Real.log (1 / d) ≤ C * Y := by
    rw [← log_one_div_abs]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log (1 / d) := hd0.log_nonneg hd
  have hSP : 0 ≤ stripRatePolynomialConstant α δ L := by
    have h1 := holeResidualCorrectionRatePolynomialConstant_nonneg hα L
    have h2 := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
    have h3 := holeResidualSharpCompactConstant_nonneg hα
    have h4 := filledOmegaC2JetBound_nonneg
    unfold stripRatePolynomialConstant
    exact add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) h2) h3)
  have h1 := holeGlobalNativeStripLogRateConstant_le_pow (b := u) hα hδ hδ1 hd0 hd ht0 ht hN
  have hu1 := hu.1
  have hu2 := hu.2
  have ht' := ht
  unfold filledDoublingT at hu2 ht'
  have h2 : 1 + (|filledDoublingA d - t| + |u + 1 - t|) ≤ 2 * (10 * C + L + 4) * Y := by
    have e1 : |filledDoublingA d - t| ≤ 10 * Real.log (1 / d) + L := abs_le.mpr ⟨by linarith, by linarith⟩
    have e2 : |u + 1 - t| ≤ 10 * Real.log (1 / d) + L + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have e3 : L ≤ L * Y := le_mul_of_one_le_right hL hY
    linarith
  have h3 : (1 / |d|) ^ 41 ≤ (C * Y) ^ 41 := pow_le_pow_left₀ (by positivity) hdY 41
  calc _ ≤ 4 * (stripRatePolynomialConstant α δ L * (2 * (10 * C + L + 4) * Y) * (C * Y) ^ 41 * N) * Y ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)) (sq_nonneg Y)
        gcongr
    _ = _ := by ring

/-- The source at distance `ρ = e^{-5k}/(6κ)` from the centre. -/
theorem far_source_le_full (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) (hY : 1 ≤ Y)
    (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hdY : 1 / |d| ≤ C * Y) (hR : 0 < R) (hR1 : R ≤ 1) (hN : 0 ≤ N)
    (ht0 : filledDoublingA d ≤ t) (ht : t ≤ filledDoublingT d + L) (k : ℕ) {E : ℝ} (hE : Real.exp (5 * k) ≤ E) :
    41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
      ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N * centreScale d t /
        ((Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ 2 *
          (Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ (α : ℝ)))) ≤
      41472 * (3 * Real.exp (L + 2)) ^ 6 *
        (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 216 * C ^ 60 * Y ^ 60 *
          E ^ 3 * N := by
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hG := holeGlobalMetricResidualConstant_nonneg hα
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hT : filledDoublingA d ≤ filledDoublingT d + L + 2 := by linarith
  have hs0 : 0 ≤ filledDoublingScale d (filledDoublingT d + L + 2) := (filledDoublingScale_pos hd0.le hd hT).le
  have hs' : filledDoublingScale d (filledDoublingT d + L + 2) ≤ 3 * Real.exp (L + 2) * (C * Y) ^ 10 :=
    (scale_le_centreScale _ _).trans (centreScale_le hd0 hd (by linarith) hC hY hdY hT (by linarith))
  have hκ' : centreScale d t ≤ 3 * Real.exp (L + 2) * (C * Y) ^ 10 :=
    centreScale_le hd0 hd (by linarith) hC hY hdY ht0 (by linarith)
  have hκ1 := one_le_centreScale d t
  rw [exp_centre_radius hκ1]
  set κ := centreScale d t
  have hκ0 : 0 < κ := by linarith
  set Q := 3 * Real.exp (L + 2) * (C * Y) ^ 10 with hQ
  have hQ0 : 0 ≤ Q := by linarith
  set ρ := Real.exp (-(5 * k)) / (6 * κ) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    have : Real.exp (-(5 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hρdef, div_le_one (by positivity)]; linarith
  have hρα : ρ ≤ ρ ^ (α : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hρ.le hρ1 α.coe_nonneg hα1.le
  have hE0 : 0 ≤ E := (Real.exp_pos _).le.trans hE
  have hρ3 : (ρ ^ 2 * ρ ^ (α : ℝ))⁻¹ ≤ 216 * Q ^ 3 * E ^ 3 := by
    have h1 : ρ⁻¹ = 6 * κ * Real.exp (5 * k) := by
      rw [hρdef, inv_div, Real.exp_neg, div_inv_eq_mul]
    calc (ρ ^ 2 * ρ ^ (α : ℝ))⁻¹ ≤ (ρ ^ 2 * ρ)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          gcongr
      _ = ρ⁻¹ ^ 3 := by rw [← pow_succ, inv_pow]
      _ = 216 * κ ^ 3 * Real.exp (5 * k) ^ 3 := by rw [h1]; ring
      _ ≤ _ := by gcongr
  rw [div_eq_mul_inv]
  calc _ ≤ 41472 * (Q ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 1 * N * Q *
          (216 * Q ^ 3 * E ^ 3))) := by
          have := hN
          gcongr
    _ = _ := by rw [hQ]; ring

end

/-- The choice of `k`, `T`, `K` for abstract data: a gradient bound `B₁ Y^{44} N`, a crude norm
`Kc ≤ B₂ Y^{41} R^{-2} N` and a source `src k` growing like `e^{15k}`. -/
theorem exists_abstract_parameters_full {α B1 B2 B5 R N Kc : ℝ} (hα : 0 < α) (hα1 : α < 1) (hB1 : 1 ≤ B1)
    (hB2 : 1 ≤ B2) (hB5 : 0 ≤ B5) (hR : 0 < R) (hR1 : R ≤ 1) (hN : 0 < N) (src : ℕ → ℝ)
    (hKc : Kc ≤ B2 * (1 + |Real.log R|) ^ 41 * (R ^ 2)⁻¹ * N)
    (hsrc : ∀ (k : ℕ) (E : ℝ), Real.exp (5 * k) ≤ E → src k ≤ B5 * (1 + |Real.log R|) ^ 60 * E ^ 3 * N) :
    ∃ (k : ℕ) (T K : ℝ), 0 < T ∧ T ≤ K ∧ α ^ k * Real.log (K / T) ≤ 1 ∧
      B1 * (1 + |Real.log R|) ^ 44 * N ≤ T ∧ src k ≤ T ∧ Kc ≤ K ∧
      Real.exp (5 * k) ≤ stripCountConstant α B2 * (1 + |Real.log R|) ^ (5 * ⌈1 / Real.log α⁻¹⌉₊) ∧
      T ≤ (B1 + B5 * stripCountConstant α B2 ^ 3) *
        (1 + |Real.log R|) ^ (60 + 15 * ⌈1 / Real.log α⁻¹⌉₊) * N := by
  obtain ⟨k, hX1, hk1, hek⟩ := exists_strip_count hα hα1 hB2 hR hR1
  have hB3 := one_le_stripCountConstant α hB2
  set Y := 1 + |Real.log R| with hYdef
  have hY : 1 ≤ Y := by have := abs_nonneg (Real.log R); linarith
  set m := ⌈1 / Real.log α⁻¹⌉₊
  set B3 := stripCountConstant α B2
  set X := B2 * Y ^ 41 * (R ^ 2)⁻¹ with hX
  have hY44 : 1 ≤ Y ^ 44 := one_le_pow₀ hY
  have h1 : 0 ≤ B1 * Y ^ 44 * N := by positivity
  have h2 : 0 ≤ B5 * B3 ^ 3 * Y ^ (60 + 15 * m) * N := by positivity
  have hNT : N ≤ B1 * Y ^ 44 * N + B5 * B3 ^ 3 * Y ^ (60 + 15 * m) * N := by
    have : N ≤ B1 * Y ^ 44 * N := le_mul_of_one_le_left hN.le (one_le_mul_of_one_le_of_one_le hB1 hY44)
    linarith
  have hsk : src k ≤ B5 * B3 ^ 3 * Y ^ (60 + 15 * m) * N :=
    (hsrc k _ hek).trans_eq (by ring)
  have hYn {j : ℕ} (hj : j ≤ 60 + 15 * m) : Y ^ j ≤ Y ^ (60 + 15 * m) := pow_le_pow_right₀ hY hj
  have hup : B1 * Y ^ 44 * N + B5 * B3 ^ 3 * Y ^ (60 + 15 * m) * N ≤
      (B1 + B5 * B3 ^ 3) * Y ^ (60 + 15 * m) * N := by
    have e1 : B1 * Y ^ 44 ≤ B1 * Y ^ (60 + 15 * m) := mul_le_mul_of_nonneg_left (hYn (by omega)) (by linarith)
    have e2 : B5 * B3 ^ 3 * Y ^ (60 + 15 * m) ≤ B5 * B3 ^ 3 * Y ^ (60 + 15 * m) :=
      mul_le_mul_of_nonneg_left (hYn (by omega)) (by positivity)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = B1 * Y ^ 44 * N + B5 * B3 ^ 3 * Y ^ (60 + 15 * m) * N := ⟨_, rfl⟩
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

/-- Numerical conditions on `k`, `T`, `K` for a full centre at height `t`. -/
def FullLiftParameterBounds (α : ℝ≥0) (δ L d t R N : ℝ) (k : ℕ) (T K : ℝ) : Prop :=
  0 < T ∧ T ≤ K ∧ (α : ℝ) ^ k * Real.log (K / T) ≤ 1 ∧
    (∀ u ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2),
      4 * holeGlobalNativeStripLogRateConstant α δ L d t u N * (1 + |Real.log R|) ^ 2 ≤ T) ∧
    8064 * ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N) ≤ T ∧
    41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
      ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N * centreScale d t /
        ((Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ 2 *
          (Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ (α : ℝ)))) ≤ T ∧
    129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
      ((holeResidualSharpCompactConstant α / R) * N) / R ^ (α : ℝ))) ≤ K

/-- **Choice of the parameters for a full centre.** -/
theorem exists_full_lift_parameters {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R N : ℝ}, FilledPole d → d ≤ 1 / 2 → 0 < R → R ≤ 1 →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 < N →
      ∀ {t : ℝ}, filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      ∃ (k : ℕ) (T K : ℝ), FullLiftParameterBounds α δ L d t R N k T K ∧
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
  obtain ⟨Bg, hBg⟩ : ∃ x, x = 8 * stripRatePolynomialConstant α δ L * (10 * C + L + 4) * C ^ 41 := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ x, x = 129600 * 128 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
    holeResidualSharpCompactConstant α * C ^ 41 := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ x, x = 41472 * (3 * Real.exp (L + 2)) ^ 6 *
    (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 216 * C ^ 60 := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ x, x = holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α := ⟨_, rfl⟩
  have hBg0 : 0 ≤ Bg := by rw [hBg]; positivity
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  have hS0 : 0 ≤ S := by rw [hSdef]; exact add_nonneg hS hG
  have hB1 : 1 ≤ Bg + 8064 * S + 1 := by linarith
  have hB2 : 1 ≤ Bc + 1 := by linarith
  have hB3 := one_le_stripCountConstant (α : ℝ) hB2
  refine ⟨Bg + 8064 * S + 1 + Bs * stripCountConstant α (Bc + 1) ^ 3 + stripCountConstant α (Bc + 1),
    60 + 15 * ⌈1 / Real.log (α : ℝ)⁻¹⌉₊, by have : 0 ≤ Bs * stripCountConstant α (Bc + 1) ^ 3 := by positivity
                                            linarith, ?_⟩
  intro d R N hd0 hd hR hR1 hdY hN t ht0 ht
  have hY : 1 ≤ 1 + |Real.log R| := by have := abs_nonneg (Real.log R); linarith
  have hY0 : 0 ≤ 1 + |Real.log R| := by linarith
  have hcrude := crude_norm_le (L := L) hα hα1 hδ hδ1 hd0 hdY hR hR1 hN.le
  rw [← hBc] at hcrude
  have hgrad (u : ℝ) (hu : u ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2)) :=
    gradient_constant_le_full hα hδ hδ1 hL hC hd0 hd hY hdY hN.le ht0 ht hu
  rw [← hBg] at hgrad
  have hfar (k : ℕ) (E : ℝ) (hE : Real.exp (5 * k) ≤ E) := far_source_le_full hα hα1 hL hC hY hd0 hd hdY hR hR1 hN.le ht0 ht k hE
  rw [← hBs] at hfar
  obtain ⟨k, T, K, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_abstract_parameters_full hα hα1 hB1 hB2 hBs0 hR hR1 hN
    (fun k => 41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
      ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N * centreScale d t /
        ((Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ 2 *
          (Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ (α : ℝ)))))
    (hcrude.trans (by gcongr; linarith)) hfar
  have hY44 : 1 ≤ (1 + |Real.log R|) ^ 44 := one_le_pow₀ hY
  have hBig {b : ℝ} (hb : b ≤ Bg + 8064 * S + 1) :
      b * (1 + |Real.log R|) ^ 44 * N ≤ T :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) hN.le).trans h4
  have hYm : (1 + |Real.log R|) ^ (5 * ⌈1 / Real.log (α : ℝ)⁻¹⌉₊) ≤
      (1 + |Real.log R|) ^ (60 + 15 * ⌈1 / Real.log (α : ℝ)⁻¹⌉₊) := pow_le_pow_right₀ hY (by omega)
  refine ⟨k, T, K, ⟨h1, h2, h3, fun u hu => (hgrad u hu).trans (hBig (by linarith)), ?_, h5, h6⟩, ?_, ?_⟩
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
