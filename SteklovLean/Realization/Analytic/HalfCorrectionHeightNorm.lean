module

public import SteklovLean.Realization.Analytic.HalfCorrectionParameters

@[expose] public section

/-! For lem:lift: polynomial bound of the height norm of the correction of the canonical half-centre lift. The
annuli around the half centre, the compact part and the end are estimated with one choice of parameters. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_be1f49e3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d)
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

/-- Bound on the annuli `-log r ≥ x₁` around the half centre, in log-polar coordinates. -/
def halfCorrectionAnnulusBound (f : CircleMeanZeroC2Jet α) (x1 M : ℝ) : Prop :=
  ∀ x : Ici (0 : ℝ), x1 ≤ x.val → ∀ φ : ℝ,
    filledUnitC2Size ((reflectedDiskJet hα (halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
      (halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
      (filledDoublingA d) θ0 0).jet le_rfl hα1.le) x φ ≤ M

/-- Bound on `t ≤ T_d + L` at distance at least `(2/3) e^{-x₁}` from the half centre, at any scale `h`. -/
def halfCorrectionCompactBound (L : ℝ) (f : CircleMeanZeroC2Jet α) (x1 M : ℝ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → filledScaledPatchC2Norm h {p : FilledCylinder (filledDoublingA d) |
    p.1.val ≤ filledDoublingT d + L ∧ 4 * (Real.exp (-x1) / 6) ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))}
    (halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) ≤ max 1 h ^ 3 * M

/-- Bound of the limit and of the weighted norm on the end `t > a + 10`. -/
def halfCorrectionEndBound (f : CircleMeanZeroC2Jet α) (M : ℝ) : Prop :=
  |(halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).1| ≤ M ∧
  ∀ i, ‖sourceRestriction {p : FilledCylinder (filledDoublingA d) | filledDoublingA d + 8 + 2 < p.1.val}
    ((halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2.val i)‖ ≤ M

/-- The three parts of the height norm of the correction, with separate bounds. -/
def halfCorrectionHeightBounds (L : ℝ) (f : CircleMeanZeroC2Jet α) (x1 M1 M2 M3 : ℝ) : Prop :=
  halfCorrectionAnnulusBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f x1 M1 ∧
  halfCorrectionCompactBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L f x1 M2 ∧
  halfCorrectionEndBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f M3

theorem halfCorrectionHeightBounds_mono {f : CircleMeanZeroC2Jet α} {x1 M1 M2 M3 M : ℝ} (h1 : M1 ≤ M)
    (h2 : M2 ≤ M) (h3 : M3 ≤ M)
    (h : halfCorrectionHeightBounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L f x1 M1 M2 M3) :
    halfCorrectionHeightBounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L f x1 M M M := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨fun x hx φ => (a1 x hx φ).trans h1,
    fun h hh => (a2 h hh).trans (mul_le_mul_of_nonneg_left h2 (by positivity)), a3.trans h3,
    fun i => (a4 i).trans h3⟩

/-- Zero data give the zero correction. -/
theorem halfCorrectionHeightBounds_zero (hL : 0 ≤ L) {M x1 : ℝ} (hM : 0 ≤ M) :
    halfCorrectionHeightBounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L (0 : CircleMeanZeroC2Jet α) x1 M M M := by
  have ht : t.val ≤ filledDoublingT d + L := by
    have : 0 ≤ Real.log (1 / d) := hd0.log_nonneg hd
    rw [hcentre]; unfold filledDoublingT; linarith
  have hz : halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α) = 0 :=
    map_zero _
  have hJ : ‖halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α)‖ ≤ 0 := by
    refine (norm_halfCorrectionJet_le (L := L) hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 ht 0).trans (le_of_eq ?_)
    rw [norm_zero, mul_zero, mul_zero, zero_div, mul_zero]
  have hv (i : Fin 6) (p : FilledCylinder (filledDoublingA d)) : values
      ((halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α)).val i) p = 0 :=
    abs_nonpos_iff.mp ((abs_values_le_norm _ p).trans ((norm_filledC2HolderJet_coordinate_le _ i).trans hJ))
  refine ⟨fun x _ φ => ?_, fun h hh => ?_, ?_, ?_⟩
  · refine (filledUnitC2Size_le _ x φ).trans ?_
    have h1 := norm_reflectedDisk_jet_le hα hα1.le
      (halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α))
      (halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 0) (filledDoublingA d) θ0 le_rfl
    linarith
  · refine (scaledPatchC2Norm_le_of_bounds _ _ hh hα1.le le_rfl (fun p _ i => by rw [hv, abs_zero])
      (fun i _ p _ q _ => by rw [hv, hv, sub_zero, abs_zero, zero_mul])).trans ?_
    rw [mul_zero, mul_zero]
    positivity
  · rw [hz]
    change |(0 : ℝ)| ≤ M
    rw [abs_zero]; exact hM
  · intro i
    rw [hz]
    refine (norm_nonexpandingSourcePullback_le _ _ _).trans ?_
    change ‖(0 : FilledCylinderSource (filledDoublingA d) α)‖ ≤ M
    rw [norm_zero]; exact hM

end

/-- Numerical conditions on `k`, `T`, `K` under which the three estimates hold. They involve only explicit
constants; `exists_lift_parameters` provides them. -/
def LiftParameterBounds (α : ℝ≥0) (δ L d R N : ℝ) (k : ℕ) (T K : ℝ) : Prop :=
  0 < T ∧ T ≤ K ∧ (α : ℝ) ^ k * Real.log (K / T) ≤ 1 ∧
    (∀ u ∈ Icc (filledDoublingA d + 1) (filledDoublingT d + L + 2),
      4 * holeGlobalNativeStripLogRateConstant α δ L d (filledDoublingA d) u N * (1 + |Real.log R|) ^ 2 ≤ T) ∧
    8064 * ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N) ≤ T ∧
    41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
      ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N /
        ((Real.exp (-(5 * k)) / 6) ^ 2 * (Real.exp (-(5 * k)) / 6) ^ (α : ℝ)))) ≤ T ∧
    129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
      ((holeResidualSharpCompactConstant α / R) * N) / R ^ (α : ℝ))) ≤ K

theorem doublingA_le_T {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) : filledDoublingA d ≤ filledDoublingT d := by
  have hlog : 0 ≤ Real.log (1 / d) := hd0.log_nonneg hd
  unfold filledDoublingT; linarith

theorem halfCorrection_annulus_part {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1), 11 ≤ L →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ) {T K : ℝ}, LiftParameterBounds α δ L d R ‖f‖ k T K →
      halfCorrectionAnnulusBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (5 * k) (Λ * T) := by
  obtain ⟨Λ, hΛ, h1⟩ := halfCorrection_annulus_schauder hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L hd0 hd t θ0 hcentre hR hR1 hδ hδ1 hL f k T K hpar
  obtain ⟨hT, hTK, hk, hP, hS1, -, hK⟩ := hpar
  have hTd := doublingA_le_T hd0 hd
  have hP' := hP (filledDoublingA d + 1) ⟨le_rfl, by linarith⟩
  refine h1 hd0 hd t θ0 hcentre hR hR1 hδ hδ1 (L := L) (by linarith) f hT hTK ?_ hS1 hK k hk
  rw [hcentre]; exact hP'

theorem halfCorrection_compact_part {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1), 11 ≤ L →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ) {T K : ℝ}, LiftParameterBounds α δ L d R ‖f‖ k T K →
      halfCorrectionCompactBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L f (5 * k)
        (Λ * ((Real.exp (-(5 * k)) / 6)⁻¹ ^ 3 * Real.exp (15 * k) * T)) := by
  obtain ⟨Λ, hΛ, h2⟩ := halfCorrection_compact_bound hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L hd0 hd t θ0 hcentre hR hR1 hδ hδ1 hL f k T K hpar h hh
  obtain ⟨hT, hTK, hk, hP, -, hS2, hK⟩ := hpar
  have hTd := doublingA_le_T hd0 hd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hρ : 0 < Real.exp (-(5 * (k : ℝ))) / 6 := by positivity
  have hρ1 : Real.exp (-(5 * (k : ℝ))) / 6 ≤ 1 := by
    have : Real.exp (-(5 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  refine (h2 hd0 hd t θ0 hcentre hR hR1 hδ hδ1 (L := L) (by linarith) hρ hρ1 hh f hT hTK
    (fun u hu => ?_) hS2 hK k hk).trans_eq (mul_left_comm _ _ _)
  rw [hcentre]; exact hP u hu

/-- The source condition of the end estimate follows from the one at small distance. -/
theorem end_source_le {α : ℝ≥0} {d L M T : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hL : 11 ≤ L) (hM : 0 ≤ M) (k : ℕ)
    (h : 41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 *
      (M / ((Real.exp (-(5 * k)) / 6) ^ 2 * (Real.exp (-(5 * k)) / 6) ^ (α : ℝ)))) ≤ T) :
    41472 * (filledDoublingScale d (filledDoublingA d + 13) ^ 2 * M) ≤ T := by
  have hTd := doublingA_le_T hd0 hd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hρ : 0 < Real.exp (-(5 * (k : ℝ))) / 6 := by positivity
  have hρ1 : Real.exp (-(5 * (k : ℝ))) / 6 ≤ 1 := by
    have : Real.exp (-(5 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  generalize Real.exp (-(5 * (k : ℝ))) / 6 = ρ at h hρ hρ1
  refine le_trans ?_ (scale_source_monotone_of_le (s := filledDoublingA d + 13) hd0.le hd α hM hρ (by linarith)
    (by linarith) h)
  have h5 : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  have h6 : ρ ^ 2 * ρ ^ (α : ℝ) ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hρ.le hρ1) h5.le (Real.rpow_le_one hρ.le hρ1 α.coe_nonneg)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right hM h6)) (sq_nonneg _)) (by norm_num)

theorem halfCorrection_end_part {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ A : ℝ → ℝ, ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1), 11 ≤ L →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ) {T K : ℝ}, LiftParameterBounds α δ L d R ‖f‖ k T K →
      halfCorrectionEndBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
        (A δ * (1 + |d|⁻¹) * (Real.exp (10 * k) * T)) := by
  obtain ⟨A, h3⟩ := halfCorrection_end_estimate hα hα1
  refine ⟨A, ?_⟩
  intro d δ R L hd0 hd t θ0 hcentre hR hR1 hδ hδ1 hL f k T K hpar
  obtain ⟨hT, hTK, hk, hP, -, hS2, hK⟩ := hpar
  have hTd := doublingA_le_T hd0 hd
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)
  refine h3 hd0 hd t θ0 hcentre hR hR1 hδ hδ1 (L := L) (by linarith) f hT hTK (fun u hu => ?_)
    (end_source_le hd0 hd hL hM0 k hS2) hK k hk
  rw [hcentre]; exact hP u ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Final arithmetic. -/
theorem height_power_arithmetic {Λ A C B Y N T d : ℝ} {n k : ℕ} (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hY : 1 ≤ Y) (hN : 0 ≤ N) (hT : 0 ≤ T) (hd0 : FilledPole d) (hdY : 1 / |d| ≤ C * Y) (hk : Real.exp (5 * k) ≤ B * Y ^ n)
    (hTB : T ≤ B * Y ^ n * N) :
    let B' := 216 * Λ * B ^ 7 + |A| * (2 * C) * B ^ 7
    let M := B' * Y ^ (7 * n + 1) * N
    Real.exp (5 * k) ≤ B' * Y ^ (7 * n + 1) ∧ Λ * T ≤ M ∧
      Λ * ((Real.exp (-(5 * k)) / 6)⁻¹ ^ 3 * Real.exp (15 * k) * T) ≤ M ∧
      A * (1 + |d|⁻¹) * (Real.exp (10 * k) * T) ≤ M := by
  intro B' M
  set Z := B * Y ^ n with hZ
  have hYn : 1 ≤ Y ^ n := one_le_pow₀ hY
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hB hYn
  have hZ0 : 0 ≤ Z := by linarith
  have hE0 := Real.exp_pos (5 * (k : ℝ))
  have hpow {j : ℕ} (hj : j ≤ 7) : Z ^ j ≤ B ^ 7 * Y ^ (7 * n + 1) := by
    calc Z ^ j ≤ Z ^ 7 := pow_le_pow_right₀ hZ1 hj
      _ = B ^ 7 * Y ^ (7 * n) := by rw [hZ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega)) (by positivity)
  have hP0 : 0 ≤ B ^ 7 * Y ^ (7 * n + 1) := by positivity
  have hA := abs_nonneg A
  have hextra : 0 ≤ |A| * (2 * C) * (B ^ 7 * Y ^ (7 * n + 1)) := by positivity
  have hextraN := mul_nonneg hextra hN
  have hB' : B' * Y ^ (7 * n + 1) = 216 * Λ * (B ^ 7 * Y ^ (7 * n + 1)) +
      |A| * (2 * C) * (B ^ 7 * Y ^ (7 * n + 1)) := by simp only [B']; ring
  have hM : M = 216 * Λ * (B ^ 7 * Y ^ (7 * n + 1)) * N +
      |A| * (2 * C) * (B ^ 7 * Y ^ (7 * n + 1)) * N := by simp only [M]; rw [hB']; ring
  have e10 : Real.exp (10 * k) = Real.exp (5 * k) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e15 : Real.exp (15 * k) = Real.exp (5 * k) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have einv : (Real.exp (-(5 * (k : ℝ))) / 6)⁻¹ = 6 * Real.exp (5 * k) := by
    rw [inv_div, Real.exp_neg, div_inv_eq_mul]
  have hE2 : Real.exp (5 * k) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hE0.le hk 2
  have hE6 : Real.exp (5 * k) ^ 6 ≤ Z ^ 6 := pow_le_pow_left₀ hE0.le hk 6
  have p1 := hpow (j := 1) (by norm_num)
  rw [pow_one] at p1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB']
    have h1 : B ^ 7 * Y ^ (7 * n + 1) ≤ Λ * (B ^ 7 * Y ^ (7 * n + 1)) := le_mul_of_one_le_left hP0 hΛ
    have h2 : 0 ≤ Λ * (B ^ 7 * Y ^ (7 * n + 1)) := by positivity
    linarith
  · rw [hM]
    have h1 : Λ * T ≤ Λ * (B ^ 7 * Y ^ (7 * n + 1) * N) :=
      mul_le_mul_of_nonneg_left (hTB.trans (mul_le_mul_of_nonneg_right p1 hN)) (by linarith)
    have h2 : 0 ≤ Λ * (B ^ 7 * Y ^ (7 * n + 1) * N) := by positivity
    linarith
  · rw [einv, e15, hM]
    calc Λ * ((6 * Real.exp (5 * k)) ^ 3 * Real.exp (5 * k) ^ 3 * T) =
          216 * Λ * (Real.exp (5 * k) ^ 6 * T) := by ring
      _ ≤ 216 * Λ * (Z ^ 6 * (Z * N)) := by gcongr
      _ = 216 * Λ * Z ^ 7 * N := by ring
      _ ≤ 216 * Λ * (B ^ 7 * Y ^ (7 * n + 1)) * N := by
          have := hpow (j := 7) le_rfl
          gcongr
      _ ≤ _ := by linarith
  · rw [e10, hM]
    have hd' : 1 + |d|⁻¹ ≤ 2 * C * Y := by
      rw [one_div] at hdY
      have : 1 ≤ C * Y := one_le_mul_of_one_le_of_one_le hC hY
      linarith
    have hd1 : 0 ≤ 1 + |d|⁻¹ := by positivity
    calc A * (1 + |d|⁻¹) * (Real.exp (5 * k) ^ 2 * T) ≤ |A| * (1 + |d|⁻¹) * (Real.exp (5 * k) ^ 2 * T) := by
          gcongr; exact le_abs_self A
      _ ≤ |A| * (2 * C * Y) * (Z ^ 2 * (Z * N)) := by gcongr
      _ = |A| * (2 * C) * (Y * Z ^ 3) * N := by ring
      _ ≤ |A| * (2 * C) * (B ^ 7 * Y ^ (7 * n + 1)) * N := by
          have h1 : Y * Z ^ 3 ≤ B ^ 7 * Y ^ (7 * n + 1) := by
            calc Y * Z ^ 3 ≤ Y * Z ^ 7 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1 (by norm_num)) (by linarith)
              _ = _ := by rw [hZ]; ring
          gcongr
      _ ≤ _ := by
          have h2 : 0 ≤ 216 * Λ * (B ^ 7 * Y ^ (7 * n + 1)) * N := by positivity
          linarith

/-- Excluding `m` more strips costs the factor `e^{15m}`. -/
theorem LiftParameterBounds.shift {α : ℝ≥0} {δ L d R N T K : ℝ} {k : ℕ} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (h : LiftParameterBounds α δ L d R N k T K) (m : ℕ) :
    LiftParameterBounds α δ L d R N (k + m) (Real.exp (15 * m) * T) (max K (Real.exp (15 * m) * T)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : 1 ≤ Real.exp (15 * m) := Real.one_le_exp (by positivity)
  have hT : T ≤ Real.exp (15 * m) * T := le_mul_of_one_le_left h1.le hE
  have hT0 : 0 < Real.exp (15 * m) * T := by positivity
  refine ⟨hT0, le_max_right _ _, ?_, fun u hu => (h4 u hu).trans hT, h5.trans hT, ?_, h7.trans (le_max_left _ _)⟩
  · have hKT : 1 ≤ K / T := (one_le_div h1).mpr h2
    have e1 : max K (Real.exp (15 * m) * T) / (Real.exp (15 * m) * T) ≤ K / T := by
      rw [div_le_iff₀ hT0]
      refine max_le ?_ (le_mul_of_one_le_left hT0.le hKT)
      calc K = K / T * T := (div_mul_cancel₀ _ h1.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hT (by linarith)
    have e2 : 1 ≤ max K (Real.exp (15 * m) * T) / (Real.exp (15 * m) * T) := (one_le_div hT0).mpr (le_max_right _ _)
    refine le_trans (mul_le_mul (pow_le_pow_of_le_one hα.le hα1.le (Nat.le_add_right k m))
      (Real.log_le_log (by linarith) e1) (Real.log_nonneg e2) (by positivity)) h3
  · have hS : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N :=
      mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
        (holeGlobalMetricResidualConstant_nonneg hα)) hR) hN
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (Real.exp_pos (15 * m)).le)
    generalize (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N = S at hS
    set ρ := Real.exp (-(5 * (k : ℝ))) / 6 with hρ
    have hρ0 : 0 < ρ := by positivity
    have e1 : Real.exp (-(5 * ((k + m : ℕ) : ℝ))) / 6 = Real.exp (-(5 * m)) * ρ := by
      rw [hρ, mul_div_assoc', ← Real.exp_add]; congr 2; push_cast; ring
    rw [e1]
    have hρα : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ0 _
    have e2 : Real.exp (-(15 * m)) * (ρ ^ 2 * ρ ^ (α : ℝ)) ≤
        (Real.exp (-(5 * m)) * ρ) ^ 2 * (Real.exp (-(5 * m)) * ρ) ^ (α : ℝ) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hρ0.le, mul_pow]
      have e3 : Real.exp (-(15 * m)) ≤ Real.exp (-(5 * m)) ^ 2 * Real.exp (-(5 * m)) ^ (α : ℝ) := by
        rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        nlinarith
      calc _ ≤ Real.exp (-(5 * m)) ^ 2 * Real.exp (-(5 * m)) ^ (α : ℝ) * (ρ ^ 2 * ρ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_right e3 (by positivity)
        _ = _ := by ring
    have e4 : S / ((Real.exp (-(5 * m)) * ρ) ^ 2 * (Real.exp (-(5 * m)) * ρ) ^ (α : ℝ)) ≤
        Real.exp (15 * m) * (S / (ρ ^ 2 * ρ ^ (α : ℝ))) := by
      refine (div_le_div_of_nonneg_left hS (by positivity) e2).trans_eq ?_
      rw [Real.exp_neg]
      field_simp
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4
      (sq_nonneg (filledDoublingScale d (filledDoublingT d + L + 2)))) (by norm_num : (0 : ℝ) ≤ 41472)
    exact h8.trans_eq (by ring)

/-- `exists_lift_parameters` in terms of `LiftParameterBounds`, with at least `m` excluded strips. -/
theorem exists_lift_parameter_bounds {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) (m : ℕ) :
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R N : ℝ}, FilledPole d → d ≤ 1 / 2 → 0 < R → R ≤ 1 →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 < N →
      ∃ (k : ℕ) (T K : ℝ), m ≤ k ∧ LiftParameterBounds α δ L d R N k T K ∧
        Real.exp (5 * k) ≤ B * (1 + |Real.log R|) ^ n ∧ T ≤ B * (1 + |Real.log R|) ^ n * N := by
  obtain ⟨B, n, hB, h⟩ := exists_lift_parameters hα hα1 hδ hδ1 hL hC
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : 1 ≤ Real.exp (15 * m) := Real.one_le_exp (by positivity)
  refine ⟨Real.exp (15 * m) * B, n, one_le_mul_of_one_le_of_one_le hE hB, fun hd0 hd hR hR1 hdY hN => ?_⟩
  obtain ⟨k, T, K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h hd0 hd hR hR1 hdY hN
  refine ⟨k + m, _, _, Nat.le_add_left m k,
    LiftParameterBounds.shift hα hα1 hR.le hN.le ⟨h1, h2, h3, h4, h5, h6, h7⟩ m, ?_, ?_⟩
  · have e : Real.exp (5 * ((k + m : ℕ) : ℝ)) = Real.exp (5 * m) * Real.exp (5 * k) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h8 (Real.exp_pos _).le (Real.exp_pos _).le
  · exact (mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le).trans_eq (by ring)

/-- A number of strips with `A Y^n ≤ e^{5k} ≤ e⁵ A Y^n`. -/
theorem exists_strip_index {A Y : ℝ} (hA : 1 ≤ A) (hY : 1 ≤ Y) (n : ℕ) :
    ∃ k : ℕ, A * Y ^ n ≤ Real.exp (5 * k) ∧ Real.exp (5 * k) ≤ Real.exp 5 * A * Y ^ n := by
  have h1 : 1 ≤ A * Y ^ n := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hY)
  have h0 : 0 < A * Y ^ n := by linarith
  have hl : 0 ≤ Real.log (A * Y ^ n) / 5 := div_nonneg (Real.log_nonneg h1) (by norm_num)
  refine ⟨⌈Real.log (A * Y ^ n) / 5⌉₊, ?_, ?_⟩
  · have h2 := Nat.le_ceil (Real.log (A * Y ^ n) / 5)
    calc A * Y ^ n = Real.exp (Real.log (A * Y ^ n)) := (Real.exp_log h0).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have h2 := (Nat.ceil_lt_add_one hl).le
    calc _ ≤ Real.exp (5 + Real.log (A * Y ^ n)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log h0]; ring


/-- The factor `e^{15 (k - k₀)}` is polynomially bounded if `e^{5k}` is. -/
theorem strip_shift_arithmetic {B1 E Y N T : ℝ} {n1 e k k0 : ℕ} (hB1 : 1 ≤ B1) (hE : 1 ≤ E) (hY : 1 ≤ Y) (hT : 0 ≤ T)
    (hk : Real.exp (5 * k) ≤ E * Y ^ e) (hTB : T ≤ B1 * Y ^ n1 * N) :
    Real.exp (5 * k) ≤ E ^ 3 * B1 * Y ^ (3 * e + n1) ∧
      Real.exp (15 * ((k - k0 : ℕ) : ℝ)) * T ≤ E ^ 3 * B1 * Y ^ (3 * e + n1) * N := by
  have hZ : 1 ≤ E * Y ^ e := one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hY)
  have hP : 1 ≤ B1 * Y ^ n1 := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hY)
  have e0 : E ^ 3 * B1 * Y ^ (3 * e + n1) = (E * Y ^ e) ^ 3 * (B1 * Y ^ n1) := by ring
  have hZ3 : 1 ≤ (E * Y ^ e) ^ 3 := one_le_pow₀ hZ
  rw [e0]
  constructor
  · calc _ ≤ E * Y ^ e := hk
      _ ≤ (E * Y ^ e) ^ 3 := le_self_pow₀ hZ (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hP
  · have h1 : Real.exp (15 * ((k - k0 : ℕ) : ℝ)) ≤ (E * Y ^ e) ^ 3 := by
      have h2 : ((k - k0 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le k k0)
      calc _ ≤ Real.exp (15 * k) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (5 * k) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hk 3
    exact (mul_le_mul h1 hTB hT (by linarith)).trans_eq (by ring)

theorem strip_index_le {B Y : ℝ} {n k k0 : ℕ} (h0 : Real.exp (5 * k0) ≤ B * Y ^ n) (h : B * Y ^ n ≤ Real.exp (5 * k)) :
    k0 ≤ k := by
  have h1 := Real.exp_le_exp.mp (h0.trans h)
  exact_mod_cast (by linarith : (k0 : ℝ) ≤ k)

/-- **The parameters for every admissible number `k` of excluded strips**: `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`. -/
theorem exists_lift_parameter_bounds_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R N : ℝ}, FilledPole d →
      d ≤ 1 / 2 → 0 < R → R ≤ 1 → 1 / |d| ≤ C * (1 + |Real.log R|) → 0 < N →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
      ∃ T K : ℝ, LiftParameterBounds α δ L d R N k T K ∧
        Real.exp (5 * k) ≤ B * (1 + |Real.log R|) ^ n ∧ T ≤ B * (1 + |Real.log R|) ^ n * N := by
  obtain ⟨B1, n1, hB1, h⟩ := exists_lift_parameter_bounds hα hα1 hδ hδ1 hL hC 0
  refine ⟨B1, n1, hB1, fun {E} hE e => ⟨E ^ 3 * B1, 3 * e + n1, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) hB1, ?_⟩⟩
  intro d R N hd0 hd hR hR1 hdY hN k hk1 hk2
  obtain ⟨k0, T, K, -, hp, h1, h2⟩ := h hd0 hd hR hR1 hdY hN
  have hs := hp.shift hα hα1 hR.le hN.le (k - k0)
  rw [Nat.add_sub_cancel' (strip_index_le h1 hk1)] at hs
  exact ⟨_, _, hs, strip_shift_arithmetic hB1 hE (le_add_of_nonneg_right (abs_nonneg _)) hp.1.le hk2 h2⟩

/-- The bound of one part of the arithmetic, with the larger constant. -/
theorem height_constants_arithmetic {Λ1 Λ2 A C B0 : ℝ} (hΛ1 : 1 ≤ Λ1) (hΛ2 : 1 ≤ Λ2) (hC : 1 ≤ C) (hB0 : 1 ≤ B0)
    (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ {Y N T d : ℝ} {k : ℕ}, 1 ≤ Y → 0 ≤ N → 0 ≤ T → FilledPole d → 1 / |d| ≤ C * Y →
      Real.exp (5 * k) ≤ B0 * Y ^ n → T ≤ B0 * Y ^ n * N →
      Real.exp (5 * k) ≤ B * Y ^ (7 * n + 1) ∧ Λ1 * T ≤ B * Y ^ (7 * n + 1) * N ∧
        Λ2 * ((Real.exp (-(5 * k)) / 6)⁻¹ ^ 3 * Real.exp (15 * k) * T) ≤ B * Y ^ (7 * n + 1) * N ∧
        A * (1 + |d|⁻¹) * (Real.exp (10 * k) * T) ≤ B * Y ^ (7 * n + 1) * N := by
  have hΛ : 1 ≤ Λ1 + Λ2 := by linarith
  have e1 : 1 ≤ (Λ1 + Λ2) * B0 ^ 7 := one_le_mul_of_one_le_of_one_le hΛ (one_le_pow₀ hB0)
  have e3 : 0 ≤ |A| * (2 * C) * B0 ^ 7 := by positivity
  refine ⟨216 * (Λ1 + Λ2) * B0 ^ 7 + |A| * (2 * C) * B0 ^ 7, by linarith, ?_⟩
  intro Y N T d k hY hN hT hd0 hdY hk hTB
  obtain ⟨m0, m1, m2, m3⟩ := height_power_arithmetic (A := A) hΛ hC hB0 hY hN hT hd0 hdY hk hTB
  have hW : 0 ≤ (Real.exp (-(5 * (k : ℝ))) / 6)⁻¹ ^ 3 * Real.exp (15 * k) * T := by positivity
  exact ⟨m0, (mul_le_mul_of_nonneg_right (by linarith) hT).trans m1,
    (mul_le_mul_of_nonneg_right (by linarith) hW).trans m2, m3⟩

/-- **The height norm of the correction for every admissible number `k` of excluded strips.** Fix `α`, `δ`, `L ≥ 11` and `C`. There
are `B₁`, `n₁`, and for all `E`, `e` constants `B`, `n`, such that for `1/|d| ≤ C Y`, `Y = 1 + |log R|`, every datum `f` and every
`k` with `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e` the three parts of the height norm with `x₁ = 5k` are at most `B Y^n ‖f‖`. -/
theorem halfCorrection_height_norm_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 11 ≤ L) (hC : 1 ≤ C) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ,
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1), 1 / |d| ≤ C * (1 + |Real.log R|) →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ), B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) →
        Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e → Real.exp (5 * k) ≤ B * (1 + |Real.log R|) ^ n ∧
        halfCorrectionHeightBounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L f (5 * k)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) (B * (1 + |Real.log R|) ^ n * ‖f‖)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) := by
  have hL0 : 0 ≤ L := by linarith
  have hpart := halfCorrection_annulus_part hα hα1
  obtain ⟨Λ1, hΛ1, h1⟩ := hpart
  have hpart := halfCorrection_compact_part hα hα1
  obtain ⟨Λ2, hΛ2, h2⟩ := hpart
  have hpart := halfCorrection_end_part hα hα1
  obtain ⟨A, h3⟩ := hpart
  have hpart := exists_lift_parameter_bounds_at hα hα1 hδ hδ1 hL0 hC
  obtain ⟨B1, n1, hB1', hpar⟩ := hpart
  refine ⟨B1, n1, hB1', fun {E} hE e => ?_⟩
  have hpart := hpar hE e
  obtain ⟨B0, n, hB0, hpar⟩ := hpart
  have hpart := height_constants_arithmetic (A := A δ) hΛ1 hΛ2 hC hB0 n
  obtain ⟨B, hB1, hB⟩ := hpart
  refine ⟨B, 7 * n + 1, hB1, ?_⟩
  intro d R hd0 hd t θ0 hcentre hR hR1 hdY f k hk1 hk2
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hB' : 1 ≤ B * (1 + |Real.log R|) ^ (7 * n + 1) := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hY)
  by_cases hf : f = 0
  · subst hf
    have hpart := hpar hd0 hd hR hR1 hdY one_pos k hk1 hk2
    obtain ⟨T, K, hp, hek, hTB⟩ := hpart
    exact ⟨(hB hY zero_le_one hp.1.le hd0 hdY hek hTB).1,
      halfCorrectionHeightBounds_zero hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 hL0
        (mul_nonneg (zero_le_one.trans hB') (norm_nonneg _))⟩
  have hpart := hpar hd0 hd hR hR1 hdY (norm_pos_iff.mpr hf) k hk1 hk2
  obtain ⟨T, K, hp, hek, hTB⟩ := hpart
  have hpart := hB hY (norm_nonneg f) hp.1.le hd0 hdY hek hTB
  obtain ⟨m0, m1, m2, m3⟩ := hpart
  exact ⟨m0, halfCorrectionHeightBounds_mono hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1
    m1 m2 m3 ⟨h1 hd0 hd t θ0 hcentre hR hR1 hδ hδ1 hL f k hp, h2 hd0 hd t θ0 hcentre hR hR1 hδ hδ1 hL f k hp,
      h3 hd0 hd t θ0 hcentre hR hR1 hδ hδ1 hL f k hp⟩⟩


end Steklov.Realization.Analytic
