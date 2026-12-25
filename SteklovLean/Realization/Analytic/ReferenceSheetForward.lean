module

public import SteklovLean.Realization.Analytic.SheetForwardCoefficients
public import SteklovLean.Realization.Analytic.SheetForwardSource

@[expose] public section

/-! **The operator `u ↦ 𝔯² J u` on a reference sheet**, from heights of finite norm to the source space, with a bound polynomial in `1/|d|` and
in the constants of the scale function. The exponents and the factor do not depend on the sheet. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_159c6538_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `λ² J u` is the flat operator. -/
theorem flatOp_eq_jacobi {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 u p) :
    flatOp (filledDoublingGlobalDrift d) (filledDoublingGlobalPotential d) u p =
      filledDoublingScale d p.1 ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p := by
  -- lines through a point
  have line1 {g : ℝ × ℝ → ℝ} {x y : ℝ} {z : ℝ × ℝ} (hg : HasFDerivAt g (realCoordinateDifferential x y) z) :
      HasDerivAt (fun t => g (t, z.2)) x z.1 := by
    have h1 : HasDerivAt (fun t : ℝ => (t, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 := (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact ((show HasFDerivAt g _ (z.1, z.2) from hg).comp_hasDerivAt z.1 h1).congr_deriv (by simp [realCoordinateDifferential])
  have line2 {g : ℝ × ℝ → ℝ} {x y : ℝ} {z : ℝ × ℝ} (hg : HasFDerivAt g (realCoordinateDifferential x y) z) :
      HasDerivAt (fun θ => g (z.1, θ)) y z.2 := by
    have h1 : HasDerivAt (fun θ : ℝ => (z.1, θ)) ((0 : ℝ), (1 : ℝ)) z.2 := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((show HasFDerivAt g _ (z.1, z.2) from hg).comp_hasDerivAt z.2 h1).congr_deriv (by simp [realCoordinateDifferential])
  obtain ⟨d0, d1, d2⟩ := smoothJet_hasFDerivAt h
  have hev := eventually_contDiffAt_two h
  have c1 : Tendsto (fun s : ℝ => (s, p.2)) (𝓝 p.1) (𝓝 p) := (Continuous.prodMk continuous_id continuous_const).tendsto p.1
  have c2 : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := (Continuous.prodMk continuous_const continuous_id).tendsto p.2
  have e1 : (fun s => deriv (fun t => u (t, p.2)) s) =ᶠ[𝓝 p.1] fun s => smoothJet u 1 (s, p.2) :=
    (c1.eventually hev).mono fun s hs => (line1 (smoothJet_hasFDerivAt hs).1).deriv
  have e2 : (fun s => deriv (fun θ => u (p.1, θ)) s) =ᶠ[𝓝 p.2] fun s => smoothJet u 2 (p.1, s) :=
    (c2.eventually hev).mono fun s hs => (line2 (smoothJet_hasFDerivAt hs).1).deriv
  rw [filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p h, e1.deriv_eq, e2.deriv_eq, (line1 d1).deriv, (line2 d2).deriv, (line1 d0).deriv]
  rfl

theorem three_lt_scale_end {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) : 3 < filledDoublingScale d (filledDoublingT d + 12) := by
  have hA := filledDoublingA_nonneg hd
  have hT : filledDoublingA d + 12 ≤ filledDoublingT d + 12 := by unfold filledDoublingT; linarith [hd0.log_nonneg hd]
  have hc := filledDoublingC_lower hd
  have hch : Real.cosh (filledDoublingA d) ≤ Real.exp (filledDoublingA d) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -filledDoublingA d ≤ filledDoublingA d)]
  have hbig : 13 * Real.exp (filledDoublingA d) ≤ 2 * Real.cosh (filledDoublingT d + 12) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (filledDoublingA d + 12) ≤ Real.exp (filledDoublingT d + 12) := Real.exp_le_exp.mpr hT
    rw [Real.exp_add] at h1
    have h2 := Real.add_one_le_exp (12 : ℝ)
    nlinarith [Real.exp_pos (filledDoublingA d), Real.exp_pos (-(filledDoublingT d + 12))]
  unfold filledDoublingScale
  rw [filledDoubling_sech_eq hd0.le hd]
  have hcp := Real.cosh_pos (filledDoublingA d)
  have h3 : 13 / 2 ≤ (Real.cosh (filledDoublingA d))⁻¹ * Real.cosh (filledDoublingT d + 12) := by
    rw [inv_mul_eq_div, le_div_iff₀ hcp]
    linarith
  rw [mul_assoc]
  nlinarith

section constants

theorem forwardConstant_le {δ S Cu Λ B c0 Q P Z E : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hC : 1 ≤ Cu) (hΛ : 0 ≤ Λ) (hQ : 0 ≤ Q) (hZ : 1 ≤ Z)
    (hCZ : Cu ≤ Q * Z) (hΛZ : Λ ≤ Q * Z) (hE : 0 ≤ E) (hP : 1 ≤ P) (h1 : Real.exp (δ * (S + 1)) ≤ E * P) (h2 : Real.exp (δ * (S + c0)) ≤ E * P) :
    forwardConstant δ S Cu Λ B c0 ≤
      (E * (Q ^ 3 * (1360 + 2730 * B) + Q ^ 2 * (Q * (2 + Q) * (32 + 24 * B))) + E * (Q ^ 2 * (8 + 6 * B)) * (1 + 16 * Q * (1 + E))) * (P ^ 2 * Z ^ 4) := by
  have hC0 : 0 ≤ Cu := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hQZ : 0 ≤ Q * Z := mul_nonneg hQ hZ0
  have c2 : Cu ^ 2 ≤ Q ^ 2 * Z ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hC0 hCZ 2
  have c3 : Cu ^ 3 ≤ Q ^ 3 * Z ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ hC0 hCZ 3
  have hΛ2 : Λ * (2 + Λ) ≤ Q * (2 + Q) * Z ^ 2 := by
    have h3 : 2 + Λ ≤ (2 + Q) * Z := by linarith
    calc _ ≤ Q * Z * ((2 + Q) * Z) := mul_le_mul hΛZ h3 (by positivity) hQZ
      _ = _ := by ring
  have z34 : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  have n1 : forwardNear Cu Λ B ≤ (Q ^ 3 * (1360 + 2730 * B) + Q ^ 2 * (Q * (2 + Q) * (32 + 24 * B))) * Z ^ 4 := by
    unfold forwardNear
    have k1 : Cu ^ 3 * (1360 + 2730 * B) ≤ Q ^ 3 * Z ^ 4 * (1360 + 2730 * B) :=
      mul_le_mul_of_nonneg_right (c3.trans (mul_le_mul_of_nonneg_left z34 (by positivity))) (by positivity)
    have k2 : Cu ^ 2 * (Λ * (2 + Λ) * (32 + 24 * B)) ≤ Q ^ 2 * Z ^ 2 * (Q * (2 + Q) * Z ^ 2 * (32 + 24 * B)) :=
      mul_le_mul c2 (mul_le_mul_of_nonneg_right hΛ2 (by positivity)) (by positivity) (by positivity)
    calc _ ≤ _ := add_le_add k1 k2
      _ = _ := by ring
  have n0 : 0 ≤ forwardNear Cu Λ B := by unfold forwardNear; positivity
  have s1 : forwardSize Cu B ≤ Q ^ 2 * (8 + 6 * B) * Z ^ 2 := by
    unfold forwardSize
    calc _ ≤ Q ^ 2 * Z ^ 2 * (8 + 6 * B) := mul_le_mul_of_nonneg_right c2 (by positivity)
      _ = _ := by ring
  have s0 : 0 ≤ forwardSize Cu B := by unfold forwardSize; positivity
  have e0 : Real.exp (δ * S) ≤ E * P := (Real.exp_le_exp.mpr (by nlinarith)).trans h1
  have hEP : 0 ≤ E * P := mul_nonneg hE hP0
  have pz : 1 ≤ P * Z := one_le_mul_of_one_le_of_one_le hP hZ
  have t1 : 1 + 16 * Cu * (1 + Real.exp (δ * (S + c0))) ≤ (1 + 16 * Q * (1 + E)) * (P * Z) := by
    have k1 : 1 + Real.exp (δ * (S + c0)) ≤ (1 + E) * P := by linarith
    have k2 : 16 * Cu * (1 + Real.exp (δ * (S + c0))) ≤ 16 * (Q * Z) * ((1 + E) * P) :=
      mul_le_mul (by linarith) k1 (by positivity) (by positivity)
    calc _ ≤ P * Z + 16 * (Q * Z) * ((1 + E) * P) := add_le_add pz k2
      _ = _ := by ring
  have r1 : Real.exp (δ * (S + 1)) * forwardNear Cu Λ B ≤
      E * (Q ^ 3 * (1360 + 2730 * B) + Q ^ 2 * (Q * (2 + Q) * (32 + 24 * B))) * (P * Z ^ 4) := by
    calc _ ≤ E * P * ((Q ^ 3 * (1360 + 2730 * B) + Q ^ 2 * (Q * (2 + Q) * (32 + 24 * B))) * Z ^ 4) := mul_le_mul h1 n1 n0 hEP
      _ = _ := by ring
  have r2 : Real.exp (δ * S) * forwardSize Cu B * (1 + 16 * Cu * (1 + Real.exp (δ * (S + c0)))) ≤
      E * (Q ^ 2 * (8 + 6 * B)) * (1 + 16 * Q * (1 + E)) * (P ^ 2 * Z ^ 3) := by
    calc _ ≤ E * P * (Q ^ 2 * (8 + 6 * B) * Z ^ 2) * ((1 + 16 * Q * (1 + E)) * (P * Z)) :=
          mul_le_mul (mul_le_mul e0 s1 s0 hEP) t1 (by positivity) (by positivity)
      _ = _ := by ring
  have p12 : P * Z ^ 4 ≤ P ^ 2 * Z ^ 4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have p34 : P ^ 2 * Z ^ 3 ≤ P ^ 2 * Z ^ 4 := mul_le_mul_of_nonneg_left z34 (by positivity)
  unfold forwardConstant
  calc _ ≤ _ := add_le_add (r1.trans (mul_le_mul_of_nonneg_left p12 (by positivity))) (r2.trans (mul_le_mul_of_nonneg_left p34 (by positivity)))
    _ = _ := by ring

theorem exp_end_le {d δ x Y : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hδ1 : δ ≤ 1) (hx : 0 ≤ x) (hY : 1 / |d| ≤ Y) :
    Real.exp (δ * (filledDoublingT d + 12 + x)) ≤ Real.exp (14 + x) * Y ^ 10 := by
  have hA := filledDoublingA_nonneg hd
  have hA2 := filledDoublingA_le_two hd0.le hd
  have hl := hd0.log_nonneg hd
  have hpos : 0 < 1 / |d| := one_div_pos.mpr hd0.abs_pos
  have hT0 : 0 ≤ filledDoublingT d + 12 + x := by unfold filledDoublingT; linarith
  have h1 : δ * (filledDoublingT d + 12 + x) ≤ (14 + x) + 10 * Real.log (1 / |d|) := by
    refine (mul_le_of_le_one_left hT0 hδ1).trans ?_
    rw [log_one_div_abs]
    unfold filledDoublingT
    linarith
  refine (Real.exp_le_exp.mpr h1).trans ?_
  rw [Real.exp_add, show (10 : ℝ) * Real.log (1 / |d|) = ((10 : ℕ) : ℝ) * Real.log (1 / |d|) by norm_num, Real.exp_nat_mul, Real.exp_log hpos]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hY 10) (Real.exp_pos _).le
end constants

namespace ReferenceSheet
variable (T : ReferenceSheet) (R : ℝ) {α : ℝ≥0}

/-- The pieces of the sheet, for small holes. -/
theorem sheetPieces {T : ReferenceSheet} {R K : ℝ} (hR : 0 < R) (hRK : 4 * R * K ≤ 1) (hfar : ∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val)
    (htop : ∀ j, (T.tF j).val + 1 < filledDoublingT T.d + 12)
    (hr : SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ K) :
    SheetPieces (filledDoublingA T.d) (filledDoublingT T.d + 12) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ := by
  have hl := T.pole.log_nonneg T.le_half
  have hAT : filledDoublingA T.d ≤ filledDoublingT T.d := by unfold filledDoublingT; linarith
  have hτ (j : Fin T.γ ⊕ Fin T.β) : filledDoublingA T.d ≤ sheetTau T.tF j := by
    match j with
    | .inl j => exact (T.tF j).2
    | .inr j => exact le_rfl
  have hpos (j : Fin T.γ ⊕ Fin T.β) : 0 < sheetHole R T.tF j := div_pos hR (filledDoublingScale_pos_all T.pole.le T.le_half _)
  refine ⟨hpos, fun j => ?_, hr.le_one, hr.disjoint, fun j => ?_, fun j => ?_, by linarith⟩
  · have hκ := (hpos j).trans (hr.above j)
    have h1 : sheetHole R T.tF j ≤ 2 * R := by
      have h2 := filledDoublingScale_ge_half T.pole.le T.le_half (hτ j)
      change R / filledDoublingScale T.d (sheetTau T.tF j) ≤ _
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : 1 ≤ K * T.κ j := by
      have := hr.inv_le j
      rwa [inv_le_iff_one_le_mul₀ hκ] at this
    nlinarith
  · match j with
    | .inl j => exact htop j
    | .inr j => change filledDoublingA T.d + 1 < _; linarith
  · match j with
    | .inl j => exact Or.inr (hfar j)
    | .inr j => exact Or.inl rfl

/-- The source space of the sheet for the scale function `𝔯`. -/
def sourceData (α : ℝ≥0) (δ c0 : ℝ) (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
    (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) :
    SheetSourceData (Fin T.γ ⊕ Fin T.β) (filledDoublingA T.d) where
  α := α
  δ := δ
  τ := sheetTau T.tF
  c := mixAngle T.θF T.θH
  Sh := sheetHole R T.tF
  c0 := c0
  ρ p := 𝔯 p / filledDoublingScale T.d p.1.val
  ρ_nonneg p hp := div_nonneg (h𝔯 p hp) (filledDoublingScale_pos_all T.pole.le T.le_half _).le

/-- **The operator `u ↦ 𝔯² J u` on a reference sheet is bounded** from the height norm to the source norm. For constants `C, Λ0, c0` and
`K, 1/r1 ≤ K1 Y^N0` with `Y ≥ 1/|d|` the bound is `A Y^N`, where `A, N` do not depend on the sheet. -/
theorem exists_source_of_height (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (T : ReferenceSheet) {R Kκ r1 K Y M : ℝ} (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
      (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) {u : ℝ × ℝ → ℝ},
      0 < R → 4 * R * Kκ ≤ 1 → (∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val) → (∀ j, (T.tF j).val + 1 < filledDoublingT T.d + 12) →
      SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ → 1 / |T.d| ≤ Y → 0 < r1 → r1 ≤ 1 → 1 ≤ K →
      r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 →
      IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 →
      0 ≤ M → (∀ p, T.outside R p → RegularAt (filledDoublingA T.d) u p) → (∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) →
      SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ (filledDoublingT T.d + 12) u M →
      ∃ q : (T.sourceData R α δ c0 𝔯 h𝔯).Space, ‖q‖ ≤ A * Y ^ N * M ∧ ∀ p, filledDoublingA T.d < p.1 → T.outside R p →
        (T.sourceData R α δ c0 𝔯 h𝔯).toFun q (sheetJetPoint (filledDoublingA T.d) p) =
          𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi T.pole.le T.le_half u p := by
  -- `Lm = q Y^10`, and both constants of the scale are at most `Q Z` with `Z = Y^(10 + 2 N0)`
  set q := 3 * Real.exp 12 with hq
  have hq1 : 1 ≤ q := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
  set Q := 2 * C * q + 2 * K1 ^ 2 + 2 * q * Λ0 + 2 * (K1 + C * q) with hQ
  set E := Real.exp (15 + 2 * c0) with hE
  have hB : 0 ≤ flatCoefficientSize := by
    unfold flatCoefficientSize
    linarith [filledDoublingGlobalDriftSize_nonneg, filledDoublingGlobalDriftLipschitzSize_nonneg, filledDoublingGlobalPotentialSize_nonneg,
      filledDoublingGlobalPotentialLipschitzSize_nonneg]
  set B := flatCoefficientSize
  have hQ0 : 0 ≤ Q := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨E * (Q ^ 3 * (1360 + 2730 * B) + Q ^ 2 * (Q * (2 + Q) * (32 + 24 * B))) + E * (Q ^ 2 * (8 + 6 * B)) * (1 + 16 * Q * (1 + E)),
    10 * 2 + (10 + 2 * N0) * 4, by positivity, ?_⟩
  intro T R Kκ r1 K Y M 𝔯 h𝔯 u hR hRK hfar htop hr hY hr0 hr1 hK hrY hKY hs hM hreg hper hb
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
  have hup := hs.isUpperScale hd0 hd hP.left.le hP.hole_pos hτ (fun j => (hP.top j).le) hC hK hr0 hr1 hΛ0 hLm1 hL
  have hmix := hs.isMixScale hd0 hd hτ (fun j => by linarith [hP.top j]) hC hK hr1 hΛ0 hLm1 hL
  have hopen {p : ℝ × ℝ} (h1 : filledDoublingA T.d < p.1) (h2 : T.outside R p) :
      p ∈ openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) := ⟨h1, h2.2⟩
  have hu : IsSheetHeight α δ (filledDoublingA T.d) (filledDoublingT T.d + 12) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ u M :=
    ⟨fun p hp => (hreg p ⟨hp.1.le, hp.2⟩).interior hp.1, hper, hb⟩
  have hc := flatCoefficients_global hd0 hd hδ hδ1 hS0 hP.left.le (three_lt_scale_end T.pole hd)
  have hfst {p : ℝ × ℝ} (hp : filledDoublingA T.d < p.1) : (sheetJetPoint (filledDoublingA T.d) p).1.val = p.1 := halfLineRetraction_eq hp.le
  set D := T.sourceData R α δ c0 𝔯 h𝔯 with hD
  have hup' : IsUpperScale (filledDoublingA T.d) (filledDoublingT T.d + 12) D.τ D.c D.Sh (2 * C * Lm + 2 * K / r1)
      (2 * Lm * Λ0 + 2 * (K + C * Lm)) fun p => D.ρ (sheetJetPoint (filledDoublingA T.d) p) := by
    have e {p : ℝ × ℝ} (hp : filledDoublingA T.d < p.1) : D.ρ (sheetJetPoint (filledDoublingA T.d) p) =
        𝔯 (sheetJetPoint (filledDoublingA T.d) p) / filledDoublingScale T.d p.1 := by
      change 𝔯 _ / filledDoublingScale T.d (sheetJetPoint (filledDoublingA T.d) p).1.val = _
      rw [hfst hp]
    refine ⟨hup.one_le, hup.lip_nonneg, fun p hp => ?_, fun p hp => ?_, fun p hp j => ?_, fun p hp => ?_, fun p hp p' hp' => ?_⟩
    · rw [e hp.1]; exact hup.pos p hp
    · rw [e hp.1]; exact hup.le p hp
    · rw [e hp.1]; exact hup.le_dist p hp j
    · rw [e (hP.left.trans_le hp)]; exact hup.ends p hp
    · rw [e hp.1, e hp'.1]; exact hup.lipschitz p hp p' hp'
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have hΛn := hup.lip_nonneg
  have hpos (P : FilledCylinder (filledDoublingA T.d)) (hp : P ∈ sheetClosedDomain D.τ D.c D.Sh) : 0 < D.ρ P :=
    div_pos (hs.pos hd0 hd hC0 hK0 hP.hole_pos hp) (filledDoublingScale_pos_all hd0 hd _)
  have hcont : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * Lm * Λ0 + 2 * (K + C * Lm), hΛn⟩) fun P hp P' hp' => ?_).continuousOn
    rw [Real.dist_eq]
    exact hmix.lipschitz P P' hp hp'
  obtain ⟨g, hg1, hg2⟩ := exists_forward_source (κ := T.κ) D hA hα hα1 hM hS0 hδ hδ1 hc0 hP hu hc hup' hpos hcont
  refine ⟨g, hg1.trans (mul_le_mul_of_nonneg_right ?_ hM), fun p hp hout => ?_⟩
  · -- the polynomial bound
    have hYN : 1 ≤ Y ^ N0 := one_le_pow₀ hY1
    set Z := Y ^ (10 + 2 * N0) with hZ
    have hZ1 : 1 ≤ Z := one_le_pow₀ hY1
    have z10 : Y ^ 10 ≤ Z := pow_le_pow_right₀ hY1 (by omega)
    have zN : Y ^ N0 ≤ Z := pow_le_pow_right₀ hY1 (by omega)
    have z2N : Y ^ N0 * Y ^ N0 ≤ Z := by rw [← pow_add]; exact pow_le_pow_right₀ hY1 (by omega)
    have hZ0 : 0 ≤ Z := by linarith
    have hLZ : Lm ≤ q * Z := mul_le_mul_of_nonneg_left z10 (by linarith)
    have hKZ : K ≤ K1 * Z := hKY.trans (mul_le_mul_of_nonneg_left zN (by linarith))
    have hKr : K / r1 ≤ K1 ^ 2 * Z := by
      rw [div_eq_mul_inv]
      calc _ ≤ K1 * Y ^ N0 * (K1 * Y ^ N0) := mul_le_mul hKY hrY (inv_pos.mpr hr0).le (by positivity)
        _ = K1 ^ 2 * (Y ^ N0 * Y ^ N0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left z2N (by positivity)
    have m1 : C * Lm ≤ C * q * Z := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLZ hC0.le
    have m2 : Lm * Λ0 ≤ q * Λ0 * Z := by
      calc _ ≤ q * Z * Λ0 := mul_le_mul_of_nonneg_right hLZ hΛ0
        _ = _ := by ring
    have p1 : 0 ≤ C * q * Z := by positivity
    have p2 : 0 ≤ K1 ^ 2 * Z := by positivity
    have p3 : 0 ≤ q * Λ0 * Z := by positivity
    have p4 : 0 ≤ K1 * Z := by positivity
    have eQ : Q * Z = 2 * (C * q * Z) + 2 * (K1 ^ 2 * Z) + 2 * (q * Λ0 * Z) + 2 * (K1 * Z + C * q * Z) := by rw [hQ]; ring
    have b1 : 2 * C * Lm + 2 * K / r1 ≤ Q * Z := by
      rw [eQ, mul_assoc, mul_div_assoc]
      linarith
    have b2 : 2 * Lm * Λ0 + 2 * (K + C * Lm) ≤ Q * Z := by
      rw [eQ, mul_assoc]
      linarith
    have hx {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + 2 * c0) : Real.exp (δ * (filledDoublingT T.d + 12 + x)) ≤ E * Y ^ 10 :=
      (exp_end_le T.pole hd hδ1 hx0 hY).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    refine (forwardConstant_le hδ hB hup.one_le hΛn hQ0 hZ1 b1 b2 hE0 hY10 (hx (x := 1) zero_le_one (by linarith)) (hx (x := 2 * c0) (by linarith) (by linarith))).trans
      (le_of_eq ?_)
    rw [hZ, ← pow_mul, ← pow_mul, ← pow_add]
  · rw [hg2 p (hopen hp hout), flatOp_eq_jacobi hd0 hd ((hreg p hout).interior hp)]
    change (𝔯 _ / filledDoublingScale T.d (sheetJetPoint (filledDoublingA T.d) p).1.val) ^ 2 * _ = _
    rw [hfst hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos (filledDoublingScale_pos_all hd0 hd p.1) 2).ne']
end ReferenceSheet


end Steklov.Realization.Analytic
