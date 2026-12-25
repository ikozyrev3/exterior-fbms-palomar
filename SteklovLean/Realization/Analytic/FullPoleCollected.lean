module

public import SteklovLean.Realization.Analytic.FullPoleHalfCutTraces

@[expose] public section

/-! **The monopoles of the full centres, collected.** For a full centre `(t₀, c)` with `t₀ ≤ T(d) + L` there is a field on the
filled sheet, regular off the centre, that solves the homogeneous problem and has the expansion (eq:monopole) at its own
cut and at all other full and half cuts, with errors at most `B R (1 + |log R|)^21` when `1/|d| ≤ D (1 + |log R|)`. The constant
`B` depends only on `α`, `δ`, the radius `r0` of the cutoff, `L` and `D`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1d466fd7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The size of the correction in powers of `Y = 1 + |log R|`. -/
theorem fullPole_size_rate {d δ t0 L D Y A B0 N g : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hta : filledDoublingA d ≤ t0) (ht : t0 ≤ filledDoublingT d + L) (hD : 0 ≤ D) (hY : 1 ≤ Y) (hdY : 1 / |d| ≤ D * Y)
    (hA : 0 ≤ A) (hB0 : 0 ≤ B0) (hg : g ≤ B0 * Real.exp (δ * t0)) (hN : N ≤ A * (1 + |d|⁻¹) * g) :
    N ≤ A * (B0 * (3 * Real.exp L)) * (1 + D) ^ 11 * Y ^ 11 := by
  have hq0 : 0 ≤ 1 / |d| := by positivity
  have hq : 1 / |d| ≤ (1 + D) * Y := hdY.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hq1 : 1 + |d|⁻¹ ≤ (1 + D) * Y := by
    rw [← one_div]
    nlinarith
  have ht0 : 0 ≤ t0 := (filledDoublingA_nonneg hd).trans hta
  have he : Real.exp (δ * t0) ≤ 3 * Real.exp L * ((1 + D) * Y) ^ 10 :=
    ((Real.exp_le_exp.mpr (mul_le_of_le_one_left ht0 hδ1)).trans (filledDoubling_exp_truncated_bound hd0 hd ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 10) (by positivity))
  have hg' : g ≤ B0 * (3 * Real.exp L * ((1 + D) * Y) ^ 10) := hg.trans (mul_le_mul_of_nonneg_left he hB0)
  have h1 : 0 ≤ 1 + |d|⁻¹ := by positivity
  have hDY : 0 ≤ (1 + D) * Y := hq0.trans hq
  calc N ≤ A * (1 + |d|⁻¹) * g := hN
    _ ≤ A * (1 + |d|⁻¹) * (B0 * (3 * Real.exp L * ((1 + D) * Y) ^ 10)) := mul_le_mul_of_nonneg_left hg' (mul_nonneg hA h1)
    _ ≤ A * ((1 + D) * Y) * (B0 * (3 * Real.exp L * ((1 + D) * Y) ^ 10)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hA) (by positivity)
    _ = _ := by ring

theorem fullPole_log_rate {d t0 L D S : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hta : filledDoublingA d ≤ t0)
    (ht : t0 ≤ filledDoublingT d + L) (hD : 0 ≤ D) (hS : 0 < S) (hdY : 1 / |d| ≤ D * (1 + |Real.log S|)) :
    1 + |Real.log (S / filledDoublingScale d t0)| ≤ (3 + 3 * Real.exp L * (1 + D) ^ 10) * (1 + |Real.log S|) ^ 10 := by
  have hk := filledDoublingScale_pos hd0.le hd hta
  have hY : 1 ≤ 1 + |Real.log S| := le_add_of_nonneg_right (abs_nonneg _)
  set Y := 1 + |Real.log S| with hYdef
  have hq0 : 0 ≤ 1 / |d| := by positivity
  have hq : 1 / |d| ≤ (1 + D) * Y := hdY.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have h1 : filledDoublingScale d t0 ≤ 3 * Real.exp L * ((1 + D) * Y) ^ 10 :=
    (filledDoublingScale_truncated_bound hd0 hd hta ht).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 10) (by positivity))
  have h2 := filledDoublingScale_inverse_bound hd0.le hd hta
  have h3 : |Real.log (filledDoublingScale d t0)| ≤ 2 + 3 * Real.exp L * ((1 + D) * Y) ^ 10 := by
    have h4 : 0 ≤ 3 * Real.exp L * ((1 + D) * Y) ^ 10 := hk.le.trans h1
    rw [abs_le]
    constructor
    · have h5 := Real.log_le_sub_one_of_pos (inv_pos.mpr hk)
      rw [Real.log_inv] at h5
      linarith
    · have h5 := Real.log_le_sub_one_of_pos hk
      linarith
  have h6 : |Real.log (S / filledDoublingScale d t0)| ≤ |Real.log S| + |Real.log (filledDoublingScale d t0)| := by
    rw [Real.log_div hS.ne' hk.ne']
    exact abs_sub _ _
  have h7 : Y ≤ Y ^ 10 := le_self_pow₀ hY (by norm_num)
  have h8 : 1 ≤ Y ^ 10 := one_le_pow₀ hY
  rw [mul_pow] at h3
  have h9 : 3 * Real.exp L * ((1 + D) ^ 10 * Y ^ 10) = 3 * Real.exp L * (1 + D) ^ 10 * Y ^ 10 := by ring
  rw [h9] at h3
  rw [add_mul]
  linarith

/-- The error at the own cut in powers of `Y`. -/
theorem fullPole_own_error_le {T C1 C2 S Y X N : ℝ} (hT : 0 ≤ T) (hC1 : 0 ≤ C1) (hS : 0 ≤ S) (hY : 1 ≤ Y)
    (hC2 : 0 ≤ C2) (hX : X ≤ C2 * Y ^ 10) (hN0 : 0 ≤ N) (hN : N ≤ C1 * Y ^ 11) :
    T * (S * X * (1 + N)) ≤ T * (C2 * (1 + C1)) * (S * Y ^ 21) := by
  have h4 : 1 ≤ Y ^ 11 := one_le_pow₀ hY
  have h2 : 1 + N ≤ (1 + C1) * Y ^ 11 := by rw [add_mul]; linarith
  calc T * (S * X * (1 + N)) ≤ T * (S * (C2 * Y ^ 10) * ((1 + C1) * Y ^ 11)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hX hS) h2 (by linarith) (by positivity)) hT
    _ = _ := by ring

theorem fullPole_cross_error_le {Q C1 S Y N : ℝ} (hQ : 0 ≤ Q) (hC1 : 0 ≤ C1) (hS : 0 ≤ S) (hY : 1 ≤ Y)
    (hN : N ≤ C1 * Y ^ 11) : Q * (S * N) ≤ Q * C1 * (S * Y ^ 21) := by
  have h1 : N ≤ C1 * Y ^ 21 := hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by norm_num)) hC1)
  calc Q * (S * N) ≤ Q * (S * (C1 * Y ^ 21)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hS) hQ
    _ = _ := by ring

/-- **The monopole of the full centre `(t, c)`**: it solves the homogeneous problem off the centre and has the expansion
(eq:monopole) at its own cut, at the other full cuts and at the half cuts, of every radius `S` with
`1/|d| ≤ D (1 + |log S|)`; the other centres are at distance more than `2 r0`. -/
structure IsFullMonopole (α : ℝ≥0) {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (c r0 D B : ℝ)
    (p : ℝ × ℝ → ℝ) (K : ℝ) : Prop where
  field : IsPuncturedField hd0.le hd (fun _ : Unit => t.val) (fun _ => c) (fun _ => 0) p (fun _ => 0)
  own : ∀ S : ℝ, 0 < S → S ≤ 1 → S / filledDoublingScale d t.val < r0 → 1 / |d| ≤ D * (1 + |Real.log S|) →
    FullCutTraces α d t.val c S p (fun _ => Real.log S + K) (fun _ => -1) (B * (S * (1 + |Real.log S|) ^ 21))
  full : ∀ (t1 : Ici (filledDoublingA d)) (θ1 S : ℝ), 0 < S → S ≤ 1 →
    S / filledDoublingScale d t1.val < t1.val - filledDoublingA d → 1 / |d| ≤ D * (1 + |Real.log S|) →
    2 * r0 < holeDist t.val c (t1.val, θ1) →
    (∀ θ, 2 * r0 < holeDist t.val c (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ S)) →
    FullCutTraces α d t1.val θ1 S p (fun _ => p (t1.val, θ1)) (fun _ => 0) (B * (S * (1 + |Real.log S|) ^ 21))
  half : ∀ (t1 : Ici (filledDoublingA d)) (θ1 S : ℝ), t1.val = filledDoublingA d → 0 < S → S ≤ 1 →
    1 / |d| ≤ D * (1 + |Real.log S|) → 2 * r0 < holeDist t.val c (t1.val, θ1) →
    (∀ x : NeckHalfAngle, 2 * r0 < holeDist t.val c (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1)
      (x.val : AddCircle (2 * Real.pi)) S)) →
    HalfCutNeumannTraces α d t1.val θ1 S p (fun _ => p (t1.val, θ1)) (fun _ => 0) (B * (S * (1 + |Real.log S|) ^ 21))

theorem fullPoleField_isFullMonopole {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {r0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2) {L D B0 A C1 C2 B d : ℝ} (hD : 0 ≤ D) (hB0 : 0 ≤ B0) (hd0 : FilledPole d)
    (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (c : ℝ) (hgap : 2 * r0 < t.val - filledDoublingA d)
    (htL : t.val ≤ filledDoublingT d + L) (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p = Real.exp (δ * p.1.val) * poleResidual r0 t.val p.1.val (centreDist t.val c p))
    (hGn : ‖G‖ ≤ B0 * Real.exp (δ * t.val)) (hA0 : 0 ≤ A)
    (hA : A = 128 * filledOmegaC2JetBound * filledCylinderCompleteC2Constant α δ)
    (hC1 : C1 = A * (B0 * (3 * Real.exp L)) * (1 + D) ^ 11) (hC2 : C2 = 3 + 3 * Real.exp L * (1 + D) ^ 10)
    (hT : 0 ≤ fullPoleTraceConstant α) (hB1 : fullPoleTraceConstant α * (C2 * (1 + C1)) ≤ B)
    (hB2 : 3 * fullCutJetConstant * C1 ≤ B) (hB3 : 3 * halfCutJetConstant * C1 ≤ B) :
    IsFullMonopole α hd0 hd t c r0 D B (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t.val c G)
      (fullPoleOwnConstant hd0 hd hα hα1 hδ hδ1 t.val c G) := by
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hN0 : 0 ≤ farJetNorm hd0 hd hα hα1 hδ hδ1 G := norm_nonneg _
  have hY (S : ℝ) : 1 ≤ 1 + |Real.log S| := le_add_of_nonneg_right (abs_nonneg _)
  have hN (S : ℝ) (hdS : 1 / |d| ≤ D * (1 + |Real.log S|)) :
      farJetNorm hd0 hd hα hα1 hδ hδ1 G ≤ C1 * (1 + |Real.log S|) ^ 11 := by
    rw [hC1]
    exact fullPole_size_rate hd0 hd hδ.le hδ1.le t.property htL hD (hY S) hdS hA0 hB0 hGn
      ((farJetNorm_le hd0 hd hα hα1 hδ hδ1 G).trans_eq (by rw [hA]; ring))
  have hrate {S : ℝ} (hS : 0 < S) : 0 ≤ S * (1 + |Real.log S|) ^ 21 :=
    mul_nonneg hS.le (pow_nonneg (zero_le_one.trans (hY S)) _)
  constructor
  · exact fullPoleField_isPuncturedField hd0 hd hα hα1 hδ hδ1 hr0 hr1 hgap hG
  · intro S hS hS1 hSr hdS
    refine (fullPoleField_own_traces hd0 hd hα hα1 hδ hδ1 hr0 hr1 t hS hS1 (by linarith) hSr).mono ?_
    refine (fullPole_own_error_le hT hC10 hS.le (hY S) hC20 ?_ hN0 (hN S hdS)).trans (mul_le_mul_of_nonneg_right hB1 (hrate hS))
    rw [hC2]
    exact fullPole_log_rate hd0 hd t.property htL hD hS hdS
  · intro t1 θ1 S hS hS1 hgap1 hdS hcentre hsep
    exact (fullPoleField_cross_traces hd0 hd hα hα1 hδ hδ1 hr0 t.property t1 θ1 hS hS1 hgap1 hcentre hsep).mono
      ((fullPole_cross_error_le (mul_nonneg (by norm_num) fullCutJetConstant_pos.le) hC10 hS.le (hY S) (hN S hdS)).trans
        (mul_le_mul_of_nonneg_right hB2 (hrate hS)))
  · intro t1 θ1 S ht1 hS hS1 hdS hcentre hsep
    exact (fullPoleField_half_traces hd0 hd hα hα1 hδ hδ1 hr0 t.property t1 ht1 θ1 hS hS1 hcentre hsep).mono
      ((fullPole_cross_error_le (mul_nonneg (by norm_num) halfCutJetConstant_pos.le) hC10 hS.le (hY S) (hN S hdS)).trans
        (mul_le_mul_of_nonneg_right hB3 (hrate hS)))

/-- The monopole of a full centre with explicit constants, together with its construction. -/
theorem exists_fullPole_source {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {r0 : ℝ}
    (hr0 : 0 < r0) (hr1 : r0 < 1 / 2) (L : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ B B0 : ℝ, 0 ≤ B ∧ 0 ≤ B0 ∧ ∀ {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (c : ℝ),
      2 * r0 < t.val - filledDoublingA d → t.val ≤ filledDoublingT d + L →
      ∃ (G : FilledCylinderSource (filledDoublingA d) α) (K : ℝ), ‖G‖ ≤ B0 * Real.exp (δ * t.val) ∧
        IsFullMonopole α hd0 hd t c r0 D B (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t.val c G) K := by
  refine (exists_fullPoleSource hα hα1 hr0 hr1).elim fun B0 h => ?_
  have hK := filledCylinderCompleteC2Constant_nonneg α hδ hδ1
  have hΩ : 0 ≤ filledOmegaC2JetBound :=
    (norm_nonneg _).trans (norm_filledOmegaC2Jet_le (d := 1 / 2) (α := α) (FilledRange.of_nonneg (by norm_num)) le_rfl hα1.le)
  have hF := fullCutJetConstant_pos
  have hH := halfCutJetConstant_pos
  have hP0 : 0 ≤ firstHolderProjectionConstant α := firstHolderProjectionConstant_nonneg α
  have hT : 0 ≤ fullPoleTraceConstant α := by unfold fullPoleTraceConstant; positivity
  have hB0 := h.1
  obtain ⟨A, hA⟩ : ∃ A, A = 128 * filledOmegaC2JetBound * filledCylinderCompleteC2Constant α δ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = A * (B0 * (3 * Real.exp L)) * (1 + D) ^ 11 := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 3 + 3 * Real.exp L * (1 + D) ^ 10 := ⟨_, rfl⟩
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hB1 : 0 ≤ fullPoleTraceConstant α * (C2 * (1 + C1)) := by positivity
  have hB2 : 0 ≤ 3 * fullCutJetConstant * C1 := by positivity
  have hB3 : 0 ≤ 3 * halfCutJetConstant * C1 := by positivity
  refine ⟨fullPoleTraceConstant α * (C2 * (1 + C1)) + 3 * fullCutJetConstant * C1 + 3 * halfCutJetConstant * C1,
    B0, by positivity, hB0, ?_⟩
  intro d hd0 hd t c hgap htL
  refine Exists.elim (h.2 t.val c hδ.le hδ1.le) fun (G : FilledCylinderSource (filledDoublingA d) α) hG => ?_
  exact ⟨G, _, hG.2, fullPoleField_isFullMonopole hα hα1 hδ hδ1 hr0 hr1 hD hB0 hd0 hd t c hgap htL G hG.1 hG.2 hA0 hA hC1 hC2 hT
    (by linarith) (by linarith) (by linarith)⟩


end Steklov.Realization.Analytic
