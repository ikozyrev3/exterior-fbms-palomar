module

public import SteklovLean.Realization.Analytic.ReferenceInverse

@[expose] public section

/-! **thm:reference** with polynomial constants. If the sheets satisfy lem:sheet and the scaled radial matrix has an inverse of norm at most
`C₁ s^{N₁}`, then for `s ≥ s₀` the reference problem has exactly one solution, of norm at most `C s^N` times the norm of the data. The numbers
`C`, `N`, `s₀` are chosen before `s` and before the pieces. The smallness of the couplings is proved here. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_4bbca897_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The geometry of a sheet and its matrix `𝒢`. -/
structure ReferenceSheetData where
  γ : ℕ
  β : ℕ
  d : ℝ
  pole : FilledPole d
  le_half : d ≤ 1 / 2
  tF : Fin γ → Ici (filledDoublingA d)
  θF : Fin γ → ℝ
  θH : Fin β → ℝ
  matrix : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ

/-- The sheet with chosen radii `κ` of the annuli in the height norm, and with the matrix as an equivalence. -/
def ReferenceSheetData.toSheet (P : ReferenceSheetData) (κ : Fin P.γ ⊕ Fin P.β → ℝ) (G : (Fin P.γ ⊕ Fin P.β → ℝ) ≃L[ℝ] (Fin P.γ ⊕ Fin P.β → ℝ)) :
    ReferenceSheet := ⟨P.γ, P.β, P.d, P.pole, P.le_half, P.tF, P.θF, P.θH, κ, G⟩

section scale
variable {EF EH : Type}

/-- The scales of the article: `R` is of size `e^{-s/2}` and `S_e` lies between `s/4` and `L s`. -/
structure IsReferenceScale (SF : EF → ℝ) (SH : EH → ℝ) (R s m L : ℝ) : Prop where
  radius_pos : 0 < R
  radius_le : R ≤ m * Real.exp (-s / 2)
  log_le : 1 + |Real.log R| ≤ m * s
  length_ge : ∀ j, s / 4 ≤ incHeight SF SH j
  length_le : ∀ j, 1 + incHeight SF SH j ≤ L * s
end scale

variable {α : ℝ≥0}

theorem SheetRadialHomogeneousPart.mono {γ β : ℕ} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ d R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2}
    {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {κ : Fin γ ⊕ Fin β → ℝ}
    {Gi : (Fin γ ⊕ Fin β → ℝ) → Fin γ ⊕ Fin β → ℝ} {ε ε' H H' : ℝ} (h : SheetRadialHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ Gi ε H)
    (hε : ε ≤ ε') (hH : H ≤ H') : SheetRadialHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ Gi ε' H' := fun Y => by
  obtain ⟨u, N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h Y
  exact ⟨u, N, h1, h2, h3, h4, h5, h6.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _)), h7,
    h8.mono (mul_le_mul_of_nonneg_right hH (norm_nonneg _)), h9⟩

theorem SheetRadialParticularPart.mono {γ β : ℕ} {δ d R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} {tF : Fin γ → Ici (filledDoublingA d)}
    {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {κ : Fin γ ⊕ Fin β → ℝ} {C Λ0 c0 Kmax H H' : ℝ}
    (h : SheetRadialParticularPart (α := α) δ hd0 hd R tF θF θH κ C Λ0 c0 Kmax H) (hH : H ≤ H') :
    SheetRadialParticularPart (α := α) δ hd0 hd R tF θF θH κ C Λ0 c0 Kmax H' := by
  intro r1 K M h1 h2 h3 hM 𝔯 q h4 h5
  obtain ⟨u, a1, a2, a3, a4, a5, a6⟩ := h h1 h2 h3 hM 𝔯 q h4 h5
  have hle : H * M ≤ H' * M := mul_le_mul_of_nonneg_right hH hM
  refine ⟨u, a1, a2, a3, a4, fun j => ?_, a6.mono hle⟩
  obtain ⟨⟨F, b1, b2⟩, N, c1, c2, c3⟩ := a5 j
  exact ⟨⟨F, b1.trans hle, b2⟩, N, c1, c2.trans hle, c3⟩

/-- Exponential decay beats the polynomial factors. -/
theorem eventually_coupling_small (c : ℝ) (n : ℕ) : ∀ᶠ s : ℝ in atTop, c * (s ^ n * Real.exp (-s / 2)) ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
  have h1 : Tendsto (fun s : ℝ => c * 2 ^ n * ((s / 2) ^ n * Real.exp (-(s / 2)))) atTop (𝓝 (c * 2 ^ n * 0)) := h.const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (Iic_mem_nhds zero_lt_one)] with s hs
  refine le_trans (le_of_eq ?_) hs
  rw [div_pow, neg_div]
  field_simp

variable (α) in
/-- The bounds of a solution by `B`: necks, source coefficients, and sheets with radii `κ`. -/
structure ReferenceBound {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
    (δ R : ℝ) (T : I → ReferenceSheet) (UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α) (zF : EF → ℝ × ℝ)
    (UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α) (zH : EH → ℝ) (u : I → ℝ × ℝ → ℝ) (B : ℝ) : Prop where
  full : ∀ e, ‖UF e‖ ≤ B
  half : ∀ e, ‖UH e‖ ≤ B
  fullCoefficient : ∀ e, ‖zF e‖ ≤ B
  halfCoefficient : ∀ e, |zH e| ≤ B
  sheet : ∀ i, SheetHeightBound α δ (filledDoublingA (T i).d) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (T i).κ
    (filledDoublingT (T i).d + 12) (u i) B

/-- The conclusion of thm:reference for given pieces, with the bound `b`: there are radii `κ` for the height norms of the sheets such that for
all sources, gauges and jumps bounded by `J` the reference problem has exactly one solution, and this solution is bounded by `b J`. -/
def HasReferenceInverse (χ : ForceProfileCutoff) (α : ℝ≥0) (δ B C K1 Λ0 c0 : ℝ) (n N0 : ℕ) {EF EH I : Type} [Fintype EF] [Fintype EH] {SF : EF → ℝ} {SH : EH → ℝ}
    (P : I → ReferenceSheetData) (R : ℝ) (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
    (eF : EF × Bool ≃ Σ i, Fin (P i).γ) (eH : EH × Bool ≃ Σ i, Fin (P i).β) (b : ℝ) : Prop :=
  ∃ (κ : ∀ i, Fin (P i).γ ⊕ Fin (P i).β → ℝ) (G : ∀ i, (Fin (P i).γ ⊕ Fin (P i).β → ℝ) ≃L[ℝ] (Fin (P i).γ ⊕ Fin (P i).β → ℝ)),
    (∀ i v, G i v = (P i).matrix.mulVec v) ∧
    (∀ i, SheetHeightRadii (sheetTau (P i).tF) (mixAngle (P i).θF (P i).θH) (sheetHole R (P i).tF) (κ i) (B * (1 + |Real.log R|) ^ n)) ∧
    ∀ (qF : ∀ e, AngularSource (SF e) α) (gF : EF → ℝ × ℝ) (qH : ∀ e, HalfAngularSource (SH e) α) (gH : EH → ℝ)
      (𝔯 q : ∀ i, FilledCylinder (filledDoublingA (P i).d) → ℝ) (j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j)
      (j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j) {J : ℝ}, 0 ≤ J → (∀ e, ‖qF e‖ ≤ J) → (∀ e, ‖gF e‖ ≤ J) → (∀ e, ‖qH e‖ ≤ J) →
      (∀ e, |gH e| ≤ J) →
      (∀ i, ((P i).toSheet (κ i) (G i)).IsSource R α δ C Λ0 c0 (K1 * (1 + |Real.log R|) ^ N0) J (𝔯 i) (q i)) → ‖j0‖ ≤ J → ‖j1‖ ≤ J →
      ∃ UF zF UH zH u v t,
        IsReferenceSolution χ hF hH (fun i => (P i).toSheet (κ i) (G i)) R eF eH qF gF qH gH
          (fun i => ((P i).toSheet (κ i) (G i)).sourceQuotient (𝔯 i) (q i)) j0 j1 UF zF UH zH u v t ∧
        ReferenceBound α hF hH δ R (fun i => (P i).toSheet (κ i) (G i)) UF zF UH zH u (b * J) ∧
        ∀ UF' zF' UH' zH' u' v' t', IsReferenceSolution χ hF hH (fun i => (P i).toSheet (κ i) (G i)) R eF eH qF gF qH gH
          (fun i => ((P i).toSheet (κ i) (G i)).sourceQuotient (𝔯 i) (q i)) j0 j1 UF' zF' UH' zH' u' v' t' →
          UF' = UF ∧ zF' = zF ∧ UH' = UH ∧ zH' = zH ∧ ∀ i p, ((P i).toSheet (κ i) (G i)).outside R p → u' i p = u i p

/-- The polynomial bookkeeping for the constants of `reference_inverse`, in terms of `X ≥ 1`. -/
theorem reference_constants {X J k h a L c1 c2 cm P2 K H Q : ℝ} (hX : 1 ≤ X) (hJ : 0 ≤ J) (hk : 0 ≤ k) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hcm : 0 ≤ cm) (hK : K = k * X) (hH : H = h * X) (hP0 : 0 ≤ P2) (hP2 : P2 ≤ L ^ 2 * X)
    (hQ : Q = 6 * K ^ 2 * ((2 + cm) * (J + a * P2 * (2 * J) + H * J))) :
    a * P2 * (2 * J) + c1 * Q ≤ (2 * a * L ^ 2 + (c1 + c2 + 2 * h * k) * (6 * k ^ 2 * (2 + cm) * (1 + 2 * a * L ^ 2 + h)) +
      h * (1 + 2 * a * L ^ 2 + h) + h) * X ^ 5 * J ∧
    a * P2 * (2 * J) + c2 * Q ≤ (2 * a * L ^ 2 + (c1 + c2 + 2 * h * k) * (6 * k ^ 2 * (2 + cm) * (1 + 2 * a * L ^ 2 + h)) +
      h * (1 + 2 * a * L ^ 2 + h) + h) * X ^ 5 * J ∧
    H * (2 * (K * Q) + (J + a * P2 * (2 * J) + H * J)) + H * J ≤ (2 * a * L ^ 2 + (c1 + c2 + 2 * h * k) *
      (6 * k ^ 2 * (2 + cm) * (1 + 2 * a * L ^ 2 + h)) + h * (1 + 2 * a * L ^ 2 + h) + h) * X ^ 5 * J := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have pw {i : ℕ} (hi : i ≤ 5) : X ^ i ≤ X ^ 5 := pow_le_pow_right₀ hX hi
  set b := 1 + 2 * a * L ^ 2 + h with hb
  have hb0 : 0 ≤ b := by positivity
  set q := 6 * k ^ 2 * (2 + cm) * b with hq
  have hq0 : 0 ≤ q := by positivity
  -- the data that remain after the particular solutions
  have e1 : a * P2 * (2 * J) ≤ 2 * a * L ^ 2 * (X * J) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 ha) (by positivity : 0 ≤ 2 * J)
    linarith
  have e2 : J + a * P2 * (2 * J) + H * J ≤ b * (X * J) := by
    have h1 : J ≤ X * J := le_mul_of_one_le_left hJ hX
    rw [hH, hb]
    linarith
  have e20 : 0 ≤ J + a * P2 * (2 * J) + H * J := by rw [hH]; positivity
  have e3 : Q ≤ q * (X ^ 3 * J) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 + cm)) (by positivity : 0 ≤ 6 * (k * X) ^ 2)
    rw [hQ, hK]
    refine h1.trans (le_of_eq ?_)
    rw [hq]
    ring
  have hXJ {i : ℕ} (hi : i ≤ 5) : X ^ i * J ≤ X ^ 5 * J := mul_le_mul_of_nonneg_right (pw hi) hJ
  have e4 : a * P2 * (2 * J) ≤ 2 * a * L ^ 2 * (X ^ 5 * J) := e1.trans (mul_le_mul_of_nonneg_left (by simpa using hXJ (i := 1) (by norm_num)) (by positivity))
  have e5 : Q ≤ q * (X ^ 5 * J) := e3.trans (mul_le_mul_of_nonneg_left (hXJ (by norm_num)) hq0)
  have hZ : 0 ≤ X ^ 5 * J := by positivity
  have r1 : 0 ≤ h * b * (X ^ 5 * J) := by positivity
  have r2 : 0 ≤ h * (X ^ 5 * J) := by positivity
  have r3 : 0 ≤ c1 * q * (X ^ 5 * J) := by positivity
  have r4 : 0 ≤ c2 * q * (X ^ 5 * J) := by positivity
  have r5 : 0 ≤ 2 * h * k * q * (X ^ 5 * J) := by positivity
  have r6 : 0 ≤ 2 * a * L ^ 2 * (X ^ 5 * J) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e5 hc1
    linarith
  · have := mul_le_mul_of_nonneg_left e5 hc2
    linarith
  · have s1 : H * (2 * (K * Q)) ≤ 2 * h * k * q * (X ^ 5 * J) := by
      have := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ 2 * (h * X) * (k * X))
      rw [hH, hK]
      linarith
    have s2 : H * (J + a * P2 * (2 * J) + H * J) ≤ h * b * (X ^ 5 * J) := by
      have t1 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ h * X)
      have t2 := mul_le_mul_of_nonneg_left (hXJ (i := 2) (by norm_num)) (by positivity : 0 ≤ h * b)
      rw [← hH] at t1
      refine t1.trans (le_trans (le_of_eq ?_) t2)
      rw [hH]
      ring
    have s3 : H * J ≤ h * (X ^ 5 * J) := by
      rw [hH, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using hXJ (i := 1) (by norm_num)) hh
    linarith

set_option maxHeartbeats 3200000 in
/-- **thm:reference.** `𝔯`, `q` are the scale functions and sources on the sheets, as in lem:sheet; `J` bounds the norms of all data. -/
theorem reference_theorem (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (δ : ℝ) {m L B C1 C K1 Λ0 c0 : ℝ} (n N1 N0 : ℕ)
    (hm : 0 ≤ m) (hL0 : 0 ≤ L) (hB : 0 ≤ B) (hC1 : 0 ≤ C1) (hC : 0 < C) :
    ∃ (A : ℝ) (N : ℕ) (s0 : ℝ), 0 ≤ A ∧ ∀ {EF EH I : Type} [Fintype EF] [Fintype EH] {SF : EF → ℝ} {SH : EH → ℝ} {P : I → ReferenceSheetData}
      {R s : ℝ}, s0 ≤ s → IsReferenceScale SF SH R s m L → ∀ (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
      (eF : EF × Bool ≃ Σ i, Fin (P i).γ) (eH : EH × Bool ≃ Σ i, Fin (P i).β),
      (∀ i j, filledDoublingA (P i).d + 1 ≤ ((P i).tF j).val) →
      (∀ i, SheetLemmaRadial hα hα1 δ (P i).pole (P i).le_half R (P i).tF (P i).θF (P i).θH (P i).matrix C K1 Λ0 c0 N0 B n) →
      ∀ M : ((EF × Bool) ⊕ (EH × Bool) → ℝ) ≃L[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ),
      (∀ ξ, M ξ = radialValue SF SH s ξ - sheetSum eF eH (fun i => (P i).matrix.mulVecLin) (radialNormal SF SH s ξ)) →
      (∀ v, ‖M.symm v‖ ≤ C1 * s ^ N1 * ‖v‖) →
      HasReferenceInverse χ α δ B C K1 Λ0 c0 n N0 P R hF hH eF eH (A * s ^ N) := by
  have hcm : 0 ≤ mixTConstant hα hα1 := zero_le_one.trans (mixTConstant_bounds (κF := Unit) (κH := Unit) hα hα1).1
  have hext : 0 ≤ halfNeumannC2ExtensionConstant := zero_le_one.trans one_le_halfExtensionConstant
  have hdn := nonconstantDirichletErrorConstant_pos.le
  have ha := neckParticularConstant_nonneg χ α
  have hc1 : 0 ≤ neckFamilyConstant χ α L := by unfold neckFamilyConstant; positivity
  have hc2 : 0 ≤ 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant := by positivity
  set k := mixTConstant hα hα1 + (1 + L) + B * m ^ n + C1 with hk
  have hk0 : 0 ≤ k := by positivity
  set h := B * m ^ n with hh
  have hh0 : 0 ≤ h := by positivity
  set p := N1 + n + 2 with hp
  set e0 := B * m * m ^ n + halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * L) with he0
  have he00 : 0 ≤ e0 := by positivity
  obtain ⟨s1, hs1⟩ := eventually_atTop.mp
    (eventually_coupling_small (2 * k ^ 3 * ((1 + 2 * mixTConstant hα hα1) * e0)) (p * 3 + (n + 1)))
  refine ⟨2 * neckParticularConstant χ α * L ^ 2 + (neckFamilyConstant χ α L + 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant +
    2 * h * k) * (6 * k ^ 2 * (2 + mixTConstant hα hα1) * (1 + 2 * neckParticularConstant χ α * L ^ 2 + h)) +
      h * (1 + 2 * neckParticularConstant χ α * L ^ 2 + h) + h, p * 5, max 1 s1, by positivity, ?_⟩
  intro EF EH I _ _ SF SH P R s hs hsc hF hH eF eH hfar hsheet M hM hMi
  have hs11 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hY1 : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hYn : (1 + |Real.log R|) ^ n ≤ m ^ n * s ^ n := (pow_le_pow_left₀ (by linarith) hsc.log_le n).trans_eq (mul_pow _ _ _)
  have pw {i j : ℕ} (hij : i ≤ j) : s ^ i ≤ s ^ j := pow_le_pow_right₀ hs11 hij
  have hX : 1 ≤ s ^ p := one_le_pow₀ hs11
  have hBY : B * (1 + |Real.log R|) ^ n ≤ h * s ^ p := by
    refine (mul_le_mul_of_nonneg_left hYn hB).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pw (by omega)) hh0
  -- the couplings
  set ε := e0 * (s ^ (n + 1) * Real.exp (-s / 2)) with hεdef
  have hexp := Real.exp_pos (-s / 2)
  have hε0 : 0 ≤ ε := by positivity
  have hεS : B * (R * (1 + |Real.log R|) ^ n) ≤ ε := by
    have h1 : R * (1 + |Real.log R|) ^ n ≤ m * Real.exp (-s / 2) * (m ^ n * s ^ n) :=
      mul_le_mul hsc.radius_le hYn (by positivity) (by positivity)
    have h2 : B * (m * Real.exp (-s / 2) * (m ^ n * s ^ n)) = B * m * m ^ n * (s ^ n * Real.exp (-s / 2)) := by ring
    have h3 : s ^ n * Real.exp (-s / 2) ≤ s ^ (n + 1) * Real.exp (-s / 2) := mul_le_mul_of_nonneg_right (pw (Nat.le_succ n)) hexp.le
    refine ((mul_le_mul_of_nonneg_left h1 hB).trans_eq h2).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) h3 (by positivity) he00
  have hεN (j) : halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * (1 + incHeight SF SH j) *
      Real.exp (-2 * incHeight SF SH j)) ≤ ε := by
    have h1 : Real.exp (-2 * incHeight SF SH j) ≤ Real.exp (-s / 2) := Real.exp_le_exp.mpr (by linarith [hsc.length_ge j])
    have h0 : 0 ≤ incHeight SF SH j := (by linarith : 0 ≤ s / 4).trans (hsc.length_ge j)
    have h2 : nonconstantDirichletErrorConstant * (1 + incHeight SF SH j) * Real.exp (-2 * incHeight SF SH j) ≤
        nonconstantDirichletErrorConstant * (L * s) * Real.exp (-s / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hsc.length_le j) hdn) h1 (Real.exp_pos _).le (by positivity)
    have h3 : s * Real.exp (-s / 2) ≤ s ^ (n + 1) * Real.exp (-s / 2) :=
      mul_le_mul_of_nonneg_right (by simpa using pw (show 1 ≤ n + 1 by omega)) hexp.le
    refine (mul_le_mul_of_nonneg_left h2 hext).trans ?_
    have h4 : halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * (L * s) * Real.exp (-s / 2)) =
        halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * L) * (s * Real.exp (-s / 2)) := by ring
    rw [h4]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) h3 (by positivity) he00
  have hsmall : 2 * (k * s ^ p) ^ 3 * ((1 + 2 * mixTConstant hα hα1) * ε) ≤ 1 := by
    refine le_trans (le_of_eq ?_) (hs1 s ((le_max_right _ _).trans hs))
    rw [hεdef, pow_add s (p * 3), pow_mul]
    ring
  choose G κ g1 g2 g3 g4 g5 g6 using hsheet
  refine ⟨κ, G, g1, g4, ?_⟩
  intro qF gF qH gH 𝔯 q j0 j1 J hJ hqF hgF hqH hgH hq hj0 hj1
  have hle {x : ℝ} (hx : x ≤ k) : x ≤ k * s ^ p := hx.trans (le_mul_of_one_le_right hk0 hX)
  have hh1 : 0 ≤ B * m ^ n := hh0
  have hsum : (fun v => sheetSum eF eH (fun i => (P i).matrix.mulVecLin) v) = fun v => sheetSumEquiv eF eH G v := by
    funext v j
    exact (congrFun (g1 (incSheet eF eH j).1 fun k => v (sheetInc eF eH _ k)) _).symm
  have key := reference_inverse (T := fun i => (P i).toSheet (κ i) (G i)) (α := α) (δ := δ) (K' := B * (1 + |Real.log R|) ^ n) (ε := ε)
    (K := k * s ^ p) (H := h * s ^ p) (Kmax := K1 * (1 + |Real.log R|) ^ N0) χ hα hα1 hF hH eF eH hsc.radius_pos hs0 hL0 hsc.length_le hεN hε0
    (by positivity) hC (fun i => ⟨hfar i, g4 i, (g5 i).mono hεS hBY⟩) (fun i => SheetRadialParticularPart.mono (hd0 := (P i).pole) (g6 i) hBY) (M := M)
    (fun ξ => (hM ξ).trans (congrArg (_ - ·) (congrFun hsum _))) (hle (by rw [hk]; linarith)) (hle (by rw [hk]; linarith))
    (fun i v => (g3 i v).trans (mul_le_mul_of_nonneg_right (hBY.trans (mul_le_mul_of_nonneg_right (by rw [hk]; linarith) (by positivity)))
      (norm_nonneg v)))
    (fun v => (hMi v).trans (mul_le_mul_of_nonneg_right (mul_le_mul (by rw [hk]; linarith) (pw (by omega)) (by positivity) hk0) (norm_nonneg v)))
    hsmall qF gF qH gH 𝔯 q j0 j1 hJ hqF hgF hqH hgH hq hj0 hj1
  have hP2 : (L * s) ^ 2 ≤ L ^ 2 * s ^ p := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pw (by omega)) (sq_nonneg L)
  have hcst := reference_constants (X := s ^ p) (J := J) (k := k) (h := h) (a := neckParticularConstant χ α) (L := L)
    (c1 := neckFamilyConstant χ α L) (c2 := 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant) (cm := mixTConstant hα hα1) (P2 := (L * s) ^ 2)
    hX hJ hk0 hh0 ha hc1 hc2 hcm rfl rfl (sq_nonneg _) hP2 rfl
  rw [← pow_mul] at hcst
  refine key.elim fun UF h => h.elim fun zF h => h.elim fun UH h => h.elim fun zH h => h.elim fun u h => h.elim fun v h => h.elim fun t h => ?_
  exact ⟨UF, zF, UH, zH, u, v, t, h.1, ⟨fun e => (h.2.1 e).trans hcst.1, fun e => (h.2.2.1 e).trans hcst.1, fun e => (h.2.2.2.1 e).trans hcst.2.1,
    fun e => (h.2.2.2.2.1 e).trans hcst.2.1, fun i => (h.2.2.2.2.2.1 i).mono hcst.2.2⟩, h.2.2.2.2.2.2⟩


end Steklov.Realization.Analytic
