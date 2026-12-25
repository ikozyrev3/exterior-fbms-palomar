module

public import SteklovLean.Realization.Analytic.FullCorrectionFarSchauder
public import SteklovLean.Realization.Analytic.HalfLiftHeightNorm

@[expose] public section

/-! For lem:lift, full centres `(t₁, θ₀)`: the correction of the canonical lift on the end `t > t₁ + 10`. The factor
`e^{δ t₁}` of the weight remains in the estimate; for `t₁ ≤ T_d + L` it is a power of `1/|d|`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_ace3fcb0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem one_le_omega_mul_global {d t : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (ht : filledDoublingA d ≤ t) :
    1 ≤ omegaInverseBound 11 * filledOmegaRadial d t := by
  rcases le_total t (filledDoublingA d + 11) with h | h
  · exact one_le_omega_mul hd0.le hd ht h
  · have h1 : filledOmegaRadial d t = 1 :=
      (filledDoublingArticleOmega_eq_exp_globalLogWeight hd0.le hd (t, 0)).symm.trans
        (articleOmega_end_eq_one hd0 hd (t, 0) h)
    rw [h1, mul_one]
    exact one_le_omegaInverseBound (by norm_num)

section
variable {d δ : ℝ} {α : ℝ≥0}

/-- If `Ω W` and its derivatives except `∂_θθ` are bounded by `M` on any strip, then `W` and
`W_t` are bounded in `C^{0,α}` there. -/
theorem norm_end_strip_le_global (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) {l l' M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p ∈ filledRadialStrip (filledDoublingA d) l l', ∀ i : Fin 6, i.val ≤ 4 →
      |values ((filledNativeCorrectionC2Jet hd0.le hd hα1 hδ hδ1 C U).val i) p| ≤ M) :
    let W := filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U
    ‖sourceRestriction (filledRadialStrip (filledDoublingA d) l l') (W.val 0)‖ ≤
      2 * (omegaDivisionConstant 11 ^ 3 * M) ∧
    ‖sourceRestriction (filledRadialStrip (filledDoublingA d) l l') (W.val 1)‖ ≤
      2 * (omegaDivisionConstant 11 ^ 3 * M) := by
  intro W
  have hQ := one_le_omegaDivisionConstant (h := 11) (by norm_num)
  have hH : 0 ≤ omegaDivisionConstant 11 ^ 3 * M := by positivity
  have hW (p : FilledCylinder (filledDoublingA d)) (hp : p ∈ filledRadialStrip (filledDoublingA d) l l') :
      |values (W.val 0) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 1) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 2) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 3) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 4) p| ≤ omegaDivisionConstant 11 ^ 3 * M := by
    have e0 : |filledOmegaMode d 0 p.1.val * values (W.val 0) p| ≤ M := h p hp 0 (by decide)
    have e1 : |filledOmegaMode d 1 p.1.val * values (W.val 0) p +
        filledOmegaMode d 0 p.1.val * values (W.val 1) p| ≤ M := h p hp 1 (by decide)
    have e2 : |0 * values (W.val 0) p + filledOmegaMode d 0 p.1.val * values (W.val 2) p| ≤ M :=
      h p hp 2 (by decide)
    have e3 : |filledOmegaMode d 2 p.1.val * values (W.val 0) p +
        2 * (filledOmegaMode d 1 p.1.val * values (W.val 1) p) +
        filledOmegaMode d 0 p.1.val * values (W.val 3) p| ≤ M := h p hp 3 (by decide)
    have e4 : |0 * values (W.val 0) p + filledOmegaMode d 1 p.1.val * values (W.val 2) p +
        0 * values (W.val 1) p + filledOmegaMode d 0 p.1.val * values (W.val 4) p| ≤ M :=
      h p hp 4 (by decide)
    rw [zero_mul, zero_add] at e2
    rw [zero_mul, zero_add, zero_mul, add_zero] at e4
    exact omega_division_arithmetic (one_le_omegaInverseBound (by norm_num))
      (one_le_omega_mul_global hd0 hd p.1.property) (Real.exp_pos _).le
      (abs_filledOmegaMode_le hd0.le hd p.1.property 1) (abs_filledOmegaMode_le hd0.le hd p.1.property 2)
      e0 e1 e2 e3 e4
  exact ⟨norm_strip_le_of_derivatives hα1 W 0 hH (fun p hp => (hW p hp).1) (fun p hp => (hW p hp).2.1)
      (fun p hp => (hW p hp).2.2.1) rfl,
    norm_strip_le_of_derivatives hα1 W 1 hH (fun p hp => (hW p hp).2.1) (fun p hp => (hW p hp).2.2.2.1)
      (fun p hp => (hW p hp).2.2.2.2) rfl⟩

end

theorem unit_scale_source_monotone {d s b M T : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (α : ℝ≥0) (hM : 0 ≤ M)
    (hs : filledDoublingA d ≤ s) (hs' : s ≤ b) (h : 41472 * (filledDoublingScale d b ^ 2 * M) ≤ T) :
    41472 * (filledDoublingScale d s ^ 2 * (M / ((1 : ℝ) ^ 2 * (1 : ℝ) ^ (α : ℝ)))) ≤ T := by
  rw [one_pow, Real.one_rpow, one_mul, div_one]
  have h1 := (filledDoublingScale_sq_bounds hd0 hd hs hs' hs hs').1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hM) (by norm_num)).trans h

/-- The correction and its derivatives on the strip `[t₁ + 8, t₁ + 11]`, just beyond the support of the source.
`T` bounds the gradient constant at heights in `[t₁ + 9, t₁ + 13]` and the source there; `k` is the number of
excluded strips. -/
theorem fullCorrection_strip_bounds {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1),
      t.val ≤ filledDoublingT d + L → ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ}, 0 < T → T ≤ K →
      (∀ b ∈ Icc (t.val + 9) (t.val + 13),
        4 * holeGlobalNativeStripLogRateConstant α δ L d t.val b ‖f‖ * (1 + |Real.log R|) ^ 2 ≤ T) →
      41472 * (filledDoublingScale d (t.val + 13) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ *
          max 1 (filledDoublingScale d t.val))) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      ∀ p ∈ filledRadialStrip (filledDoublingA d) (t.val + 8) (t.val + 8 + 3),
      ∀ i : Fin 6, |values ((fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).val i) p| ≤
        Real.exp (10 * k) * (Λ * T) := by
  obtain ⟨Λ, hΛ, hfar⟩ := fullCorrection_far_schauder hα hα1
  refine ⟨Λ + 1, by linarith, ?_⟩
  intro d δ R L hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht f T K hT hTK hP hS hK k hk p hp i
  obtain ⟨u, ψ⟩ := p
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
  have hu1 : t.val + 8 ≤ u.val := hp.1
  have hu2 : u.val ≤ t.val + 8 + 3 := hp.2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let x : Ici (0 : ℝ) := ⟨5 * k, by simp only [mem_Ici]; positivity⟩
  have hr0 : 0 < Real.exp (-x.val) := Real.exp_pos _
  have hr1 : Real.exp (-x.val) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ x.val from x.property])
  let s : Ici (filledDoublingA d) := ⟨u.val + Real.exp (-x.val), by
    simp only [mem_Ici]; linarith [show filledDoublingA d ≤ t.val from t.property]⟩
  have hs1 : s.val + 1 ∈ Icc (t.val + 9) (t.val + 13) := by
    change t.val + 9 ≤ u.val + Real.exp (-x.val) + 1 ∧
      u.val + Real.exp (-x.val) + 1 ≤ t.val + 13
    constructor <;> linarith
  have hdist : 2 * 1 + Real.exp (-0) ≤ dist ((s, (θ : AddCircle (2 * Real.pi))) :
      FilledCylinder (filledDoublingA d)) (t, (θ0 : AddCircle (2 * Real.pi))) := by
    rw [neg_zero, Real.exp_zero, Prod.dist_eq]
    refine le_trans ?_ (le_max_left _ _)
    change _ ≤ dist (u.val + Real.exp (-x.val)) t.val
    rw [Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _)
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)
  have hM1 := mul_nonneg hM0 (zero_le_one.trans (le_max_left 1 (filledDoublingScale d t.val)))
  have ha0 : filledDoublingA d ≤ s.val + 1 := by
    have : filledDoublingA d ≤ s.val := s.property
    linarith
  have hS' := unit_scale_source_monotone hd0.le hd α hM1 ha0 hs1.2 hS
  have hsize := hfar hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht one_pos le_rfl le_rfl s θ hdist f hT hTK
    (hP _ hs1) hS' hK k hk x
    (by change (0 : ℝ) + 5 * k ≤ 5 * k; linarith) Real.pi
  obtain ⟨b0, b1, b2⟩ := fullCorrectionJet_first_bounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 ht f
    (s.val + 1) (u, (θ : AddCircle (2 * Real.pi))) (by change u.val ≤ u.val + Real.exp (-x.val) + 1; linarith)
  have hP0 := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val (s.val + 1) ‖f‖
  have hexp : Real.exp (2 * x.val) = Real.exp (10 * k) := by
    congr 1; change 2 * (5 * (k : ℝ)) = 10 * k; ring
  rw [← hexp]
  exact abs_le_of_reflectedDisk hα hα1.le _
    (fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) le_rfl x u θ (by linarith) hsize
    (b0.trans (value_bound_arithmetic hP0 hR1 (sq_nonneg _) (hP _ hs1)))
    (b1.trans (hP _ hs1)) (b2.trans (hP _ hs1)) i

/-- **The correction of the canonical full-centre lift on the end.** The limit `C` and the weighted `C^{0,α}`
norms of all six coordinates of `U` on `t > t₁ + 10` are at most `A (1 + 1/|d|) e^{δ t₁} e^{10k} T`, `A = A(α, δ)`. Here
`T` bounds the gradient constant of the correction at heights in `[t₁ + 9, t₁ + 13]` and the source there,
and `k` is the number of excluded strips, `α^k log (K/T) ≤ 1`, `K` the crude norm. -/
theorem fullCorrection_end_estimate {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ A : ℝ → ℝ, ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1),
      t.val ≤ filledDoublingT d + L → ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ}, 0 < T → T ≤ K →
      (∀ b ∈ Icc (t.val + 9) (t.val + 13),
        4 * holeGlobalNativeStripLogRateConstant α δ L d t.val b ‖f‖ * (1 + |Real.log R|) ^ 2 ≤ T) →
      41472 * (filledDoublingScale d (t.val + 13) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ *
          max 1 (filledDoublingScale d t.val))) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      let z := fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
      |z.1| ≤ A δ * (1 + |d|⁻¹) * Real.exp (δ * t.val) * (Real.exp (10 * k) * T) ∧
      ∀ i, ‖sourceRestriction {p : FilledCylinder (filledDoublingA d) | t.val + 8 + 2 < p.1.val}
        (z.2.val i)‖ ≤ A δ * (1 + |d|⁻¹) * Real.exp (δ * t.val) * (Real.exp (10 * k) * T) := by
  obtain ⟨Λ, hΛ, h⟩ := fullCorrection_strip_bounds hα hα1
  refine ⟨fun δ => endCutoffConstant α δ * (Real.exp (δ * 8) *
    (2 * (omegaDivisionConstant 11 ^ 3 * Λ))), ?_⟩
  intro d δ R L hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht f T K hT hTK hP hS hK k hk z
  have hstrip := h hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht f hT hTK hP hS hK k hk
  have hM : 0 ≤ Real.exp (10 * k) * (Λ * T) := by positivity
  obtain ⟨n0, n1⟩ := norm_end_strip_le_global hd0 hd hα1.le hδ.le hδ1.le z.1 z.2 hM
    (fun p hp i _ => hstrip p hp i)
  have hq := fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfull hR hR1 hα hα1 f
  have hc := fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
  have hzero (p : FilledCylinder (filledDoublingA d)) (hp : t.val + 8 < p.1.val) :
      filledWeightedEndJacobi δ z.1 z.2 p = 0 := by
    rw [hc.1 p, filledPhysicalPeriodizedForcing_zero_far hd0.le hd t θ0 _
      (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfull hR hR1 hα hα1 f).property p
      hp.le, mul_zero]
  obtain ⟨r0, r1⟩ := filledEnd_cutoff_estimate hα hα1 (filledDoublingC_lower hd) (filledDoublingC_upper hd0.le)
    hd hd0.ne' (filledDoublingA_nonneg hd) hδ hδ1 (zeroField_filledDoublingA hd0.le hd)
    (filledDoubling_critical_relation hd) z.1 z.2 (by linarith [show filledDoublingA d ≤ t.val from t.property]) hzero n0 n1
  have hfin : endCutoffConstant α δ * (1 + |d|⁻¹) * (Real.exp (δ * (t.val + 8)) *
      (2 * (omegaDivisionConstant 11 ^ 3 * (Real.exp (10 * k) * (Λ * T))))) =
      endCutoffConstant α δ * (Real.exp (δ * 8) * (2 * (omegaDivisionConstant 11 ^ 3 * Λ))) * (1 + |d|⁻¹) *
        Real.exp (δ * t.val) * (Real.exp (10 * k) * T) := by
    rw [show δ * (t.val + 8) = δ * t.val + δ * 8 by ring, Real.exp_add]; ring
  exact ⟨r0.trans_eq hfin, fun i => (r1 i).trans_eq hfin⟩


end Steklov.Realization.Analytic
