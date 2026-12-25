module

public import SteklovLean.Realization.Analytic.FullCorrectionEndEstimate
public import SteklovLean.Realization.Analytic.FullCorrectionParameters

@[expose] public section

/-! For lem:lift: polynomial bound of the height norm of the correction of the canonical lift from a full centre
`(t₁, θ₀)`, `4 ≤ k(t₁)(t₁ - a)`. The annuli around the centre, the compact part and the end `t > t₁ + 10` are estimated
with one choice of parameters. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2dfdaad3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem log_centreScale_nonneg (d t : ℝ) : 0 ≤ Real.log (centreScale d t) := Real.log_nonneg (one_le_centreScale d t)

theorem scale_mul_exp_centreScale (d t : ℝ) :
    filledDoublingScale d t * Real.exp (-Real.log (centreScale d t)) ≤ 1 := by
  have h := one_le_centreScale d t
  rw [Real.exp_neg, Real.exp_log (by linarith), ← div_eq_mul_inv]
  exact (div_le_one (by linarith)).mpr (scale_le_centreScale d t)

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

/-- Bound on the annuli `-log r ≥ x₁` around the full centre, in log-polar coordinates on the sheet. -/
def fullCorrectionAnnulusBound (f : CircleMeanZeroC2Jet α) (x1 M : ℝ) : Prop :=
  ∀ x : Ici (Real.log (centreScale d t.val)), x1 ≤ x.val → ∀ φ : ℝ,
    filledUnitC2Size ((reflectedDiskJet hα (fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
      (fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
      t.val θ0 (Real.log (centreScale d t.val))).jet (log_centreScale_nonneg d t.val) hα1.le) x φ ≤ M

/-- Bound on `t ≤ T_d + L` at distance at least `(2/3) e^{-x₁}` from the full centre, at any scale `h`. -/
def fullCorrectionCompactBound (L : ℝ) (f : CircleMeanZeroC2Jet α) (x1 M : ℝ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → filledScaledPatchC2Norm h {p : FilledCylinder (filledDoublingA d) |
    p.1.val ≤ filledDoublingT d + L ∧ 4 * (Real.exp (-x1) / 6) ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))}
    (fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) ≤ max 1 h ^ 3 * M

/-- Bound of the limit and of the weighted norm on the end `t > t₁ + 10`. -/
def fullCorrectionEndBound (f : CircleMeanZeroC2Jet α) (M : ℝ) : Prop :=
  |(fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).1| ≤ M ∧
  ∀ i, ‖sourceRestriction {p : FilledCylinder (filledDoublingA d) | t.val + 8 + 2 < p.1.val}
    ((fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).2.val i)‖ ≤ M

/-- The three parts of the height norm of the correction, with separate bounds. -/
def fullCorrectionHeightBounds (L : ℝ) (f : CircleMeanZeroC2Jet α) (x1 M1 M2 M3 : ℝ) : Prop :=
  fullCorrectionAnnulusBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f x1 M1 ∧
  fullCorrectionCompactBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L f x1 M2 ∧
  fullCorrectionEndBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f M3

theorem fullCorrectionHeightBounds_mono {f : CircleMeanZeroC2Jet α} {x1 M1 M2 M3 M : ℝ} (h1 : M1 ≤ M)
    (h2 : M2 ≤ M) (h3 : M3 ≤ M)
    (h : fullCorrectionHeightBounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L f x1 M1 M2 M3) :
    fullCorrectionHeightBounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L f x1 M M M := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨fun x hx φ => (a1 x hx φ).trans h1,
    fun h hh => (a2 h hh).trans (mul_le_mul_of_nonneg_left h2 (by positivity)), a3.trans h3,
    fun i => (a4 i).trans h3⟩

/-- Zero data give the zero correction. -/
theorem fullCorrectionHeightBounds_zero (ht : t.val ≤ filledDoublingT d + L) {M x1 : ℝ} (hM : 0 ≤ M) :
    fullCorrectionHeightBounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L (0 : CircleMeanZeroC2Jet α) x1 M M M := by
  have hz : fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α) = 0 :=
    map_zero _
  have hJ : ‖fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α)‖ ≤ 0 := by
    refine (norm_fullCorrectionJet_le (L := L) hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 ht 0).trans (le_of_eq ?_)
    rw [norm_zero, mul_zero, mul_zero, zero_div, mul_zero]
  have hv (i : Fin 6) (p : FilledCylinder (filledDoublingA d)) : values
      ((fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α)).val i) p = 0 :=
    abs_nonpos_iff.mp ((abs_values_le_norm _ p).trans ((norm_filledC2HolderJet_coordinate_le _ i).trans hJ))
  refine ⟨fun x _ φ => ?_, fun h hh => ?_, ?_, ?_⟩
  · refine (filledUnitC2Size_le _ x φ).trans ?_
    have h1 := norm_reflectedDisk_jet_le hα hα1.le
      (fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 (0 : CircleMeanZeroC2Jet α))
      (fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 0) t.val θ0 (log_centreScale_nonneg d t.val)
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

/-- Excluding `m` more strips costs the factor `e^{15m}`. -/
theorem FullLiftParameterBounds.shift {α : ℝ≥0} {δ L d t R N T K : ℝ} {k : ℕ} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (h : FullLiftParameterBounds α δ L d t R N k T K) (m : ℕ) :
    FullLiftParameterBounds α δ L d t R N (k + m) (Real.exp (15 * m) * T) (max K (Real.exp (15 * m) * T)) := by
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
  · have hS : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N *
        centreScale d t :=
      mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
        (holeGlobalMetricResidualConstant_nonneg hα)) hR) hN) (zero_le_one.trans (one_le_centreScale d t))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (Real.exp_pos (15 * m)).le)
    generalize (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * N * centreScale d t = S at hS
    set ρ := Real.exp (-(Real.log (centreScale d t) + 5 * (k : ℝ))) / 6 with hρ
    have hρ0 : 0 < ρ := by positivity
    have e1 : Real.exp (-(Real.log (centreScale d t) + 5 * ((k + m : ℕ) : ℝ))) / 6 = Real.exp (-(5 * m)) * ρ := by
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

/-- `exists_full_lift_parameters` with at least `m` excluded strips. -/
theorem exists_full_lift_parameter_bounds {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) (m : ℕ) :
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R N : ℝ}, FilledPole d → d ≤ 1 / 2 → 0 < R → R ≤ 1 →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 < N →
      ∀ {t : ℝ}, filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      ∃ (k : ℕ) (T K : ℝ), m ≤ k ∧ FullLiftParameterBounds α δ L d t R N k T K ∧
        Real.exp (5 * k) ≤ B * (1 + |Real.log R|) ^ n ∧ T ≤ B * (1 + |Real.log R|) ^ n * N := by
  obtain ⟨B, n, hB, h⟩ := exists_full_lift_parameters hα hα1 hδ hδ1 hL hC
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : 1 ≤ Real.exp (15 * m) := Real.one_le_exp (by positivity)
  refine ⟨Real.exp (15 * m) * B, n, one_le_mul_of_one_le_of_one_le hE hB,
    fun hd0 hd hR hR1 hdY hN t ht0 ht => ?_⟩
  have h' := h hd0 hd hR hR1 hdY hN ht0 ht
  obtain ⟨k, T, K, h1, h8, h9⟩ := h'
  refine ⟨k + m, _, _, Nat.le_add_left m k, FullLiftParameterBounds.shift hα hα1 hR.le hN.le h1 m, ?_, ?_⟩
  · have e : Real.exp (5 * ((k + m : ℕ) : ℝ)) = Real.exp (5 * m) * Real.exp (5 * k) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h8 (Real.exp_pos _).le (Real.exp_pos _).le
  · exact (mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le).trans_eq (by ring)

/-- **The common radii of the annuli**: `e^{-5k}` in the conformal scale of the centre at height `t`. The number `k` is the same
for all centres and all fields. -/
def stripRadius (d t : ℝ) (k : ℕ) : ℝ := Real.exp (-(Real.log (centreScale d t) + 5 * k))

theorem stripRadius_pos (d t : ℝ) (k : ℕ) : 0 < stripRadius d t k := Real.exp_pos _

theorem stripRadius_le {d t K : ℝ} {k : ℕ} (hK : 0 < K) (hk : K ≤ Real.exp (5 * k)) : stripRadius d t k ≤ K⁻¹ := by
  have h := log_centreScale_nonneg d t
  calc stripRadius d t k ≤ Real.exp (-(5 * k)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (5 * k))⁻¹ := Real.exp_neg _
    _ ≤ K⁻¹ := inv_anti₀ hK hk

theorem stripRadius_inv_le {d t C Y E : ℝ} {k e : ℕ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hC : 1 ≤ C) (hY : 1 ≤ Y)
    (hdY : 1 / |d| ≤ C * Y) (ht0 : filledDoublingA d ≤ t) (ht : t ≤ filledDoublingT d + 1) (hk : Real.exp (5 * k) ≤ E * Y ^ e) :
    (stripRadius d t k)⁻¹ ≤ 3 * Real.exp 1 * C ^ 10 * E * Y ^ (10 + e) := by
  have h1 : centreScale d t ≤ 3 * Real.exp 1 * (C * Y) ^ 10 := centreScale_le hd0 hd zero_le_one hC hY hdY ht0 ht
  have h2 : 0 < centreScale d t := one_pos.trans_le (one_le_centreScale d t)
  unfold stripRadius
  rw [← Real.exp_neg, neg_neg, Real.exp_add, Real.exp_log h2]
  calc _ ≤ 3 * Real.exp 1 * (C * Y) ^ 10 * (E * Y ^ e) := mul_le_mul h1 hk (Real.exp_pos _).le (h2.le.trans h1)
    _ = _ := by rw [pow_add]; ring

/-- **The parameters for every admissible number `k` of excluded strips.** -/
theorem exists_full_lift_parameter_bounds_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R N : ℝ}, FilledPole d →
      d ≤ 1 / 2 → 0 < R → R ≤ 1 → 1 / |d| ≤ C * (1 + |Real.log R|) → 0 < N →
      ∀ {t : ℝ}, filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
      ∃ T K : ℝ, FullLiftParameterBounds α δ L d t R N k T K ∧
        Real.exp (5 * k) ≤ B * (1 + |Real.log R|) ^ n ∧ T ≤ B * (1 + |Real.log R|) ^ n * N := by
  obtain ⟨B1, n1, hB1, h⟩ := exists_full_lift_parameter_bounds hα hα1 hδ hδ1 hL hC 0
  refine ⟨B1, n1, hB1, fun {E} hE e => ⟨E ^ 3 * B1, 3 * e + n1, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) hB1, ?_⟩⟩
  intro d R N hd0 hd hR hR1 hdY hN t ht0 ht k hk1 hk2
  obtain ⟨k0, T, K, -, hp, h1, h2⟩ := h hd0 hd hR hR1 hdY hN ht0 ht
  have hs := hp.shift hα hα1 hR.le hN.le (k - k0)
  rw [Nat.add_sub_cancel' (strip_index_le h1 hk1)] at hs
  exact ⟨_, _, hs, strip_shift_arithmetic hB1 hE (le_add_of_nonneg_right (abs_nonneg _)) hp.1.le hk2 h2⟩

theorem fullCorrection_annulus_part {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1), t.val + 11 ≤ filledDoublingT d + L →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ) {T K : ℝ}, FullLiftParameterBounds α δ L d t.val R ‖f‖ k T K →
      fullCorrectionAnnulusBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
        (Real.log (centreScale d t.val) + 5 * k) (Λ * T) := by
  obtain ⟨Λ, hΛ, h1⟩ := fullCorrection_annulus_schauder hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L hd0 hd t θ0 hfull hR hR1 hδ hδ1 hL f k T K hpar
  obtain ⟨hT, hTK, hk, hP, hS1, -, hK⟩ := hpar
  have ha : filledDoublingA d ≤ t.val := t.property
  exact h1 hd0 hd t θ0 hfull hR hR1 hδ hδ1 (L := L) (by linarith) (log_centreScale_nonneg d t.val)
    (scale_mul_exp_centreScale d t.val) f hT hTK (hP _ ⟨by linarith, by linarith⟩) hS1 hK k hk

theorem fullCorrection_compact_part {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1), t.val + 11 ≤ filledDoublingT d + L →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ) {T K : ℝ}, FullLiftParameterBounds α δ L d t.val R ‖f‖ k T K →
      fullCorrectionCompactBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L f (Real.log (centreScale d t.val) + 5 * k)
        (Λ * ((Real.exp (-(Real.log (centreScale d t.val) + 5 * k)) / 6)⁻¹ ^ 3 * Real.exp (15 * k) * T)) := by
  obtain ⟨Λ, hΛ, h2⟩ := fullCorrection_compact_bound hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L hd0 hd t θ0 hfull hR hR1 hδ hδ1 hL f k T K hpar h hh
  obtain ⟨hT, hTK, hk, hP, -, hS2, hK⟩ := hpar
  have hκ := log_centreScale_nonneg d t.val
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hρ : 0 < Real.exp (-(Real.log (centreScale d t.val) + 5 * (k : ℝ))) / 6 := by positivity
  have hρ1 : Real.exp (-(Real.log (centreScale d t.val) + 5 * (k : ℝ))) / 6 ≤ 1 := by
    have : Real.exp (-(Real.log (centreScale d t.val) + 5 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  exact (h2 hd0 hd t θ0 hfull hR hR1 hδ hδ1 (L := L) (by linarith) hρ hρ1 hh f hT hTK hP hS2 hK k hk).trans_eq
    (mul_left_comm _ _ _)

/-- The source condition of the end estimate follows from the one at small distance. -/
theorem end_source_le_full {α : ℝ≥0} {d b s M ρ T : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : filledDoublingA d ≤ s) (hs' : s ≤ b)
    (h : 41472 * (filledDoublingScale d b ^ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T) :
    41472 * (filledDoublingScale d s ^ 2 * M) ≤ T := by
  refine le_trans ?_ (scale_source_monotone_of_le (s := s) hd0.le hd α hM hρ hs hs' h)
  have h5 : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  have h6 : ρ ^ 2 * ρ ^ (α : ℝ) ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hρ.le hρ1) h5.le (Real.rpow_le_one hρ.le hρ1 α.coe_nonneg)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right hM h6)) (sq_nonneg _)) (by norm_num)

theorem fullCorrection_end_part {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ A : ℝ → ℝ, ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1), t.val + 11 ≤ filledDoublingT d + L →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ) {T K : ℝ}, FullLiftParameterBounds α δ L d t.val R ‖f‖ k T K →
      fullCorrectionEndBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
        (A δ * (1 + |d|⁻¹) * Real.exp (δ * t.val) * (Real.exp (10 * k) * T)) := by
  obtain ⟨A, h3⟩ := fullCorrection_end_estimate hα hα1
  refine ⟨A, ?_⟩
  intro d δ R L hd0 hd t θ0 hfull hR hR1 hδ hδ1 hL f k T K hpar
  obtain ⟨hT, hTK, hk, hP, -, hS2, hK⟩ := hpar
  have ha : filledDoublingA d ≤ t.val := t.property
  have hκ := log_centreScale_nonneg d t.val
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hρ : 0 < Real.exp (-(Real.log (centreScale d t.val) + 5 * (k : ℝ))) / 6 := by positivity
  have hρ1 : Real.exp (-(Real.log (centreScale d t.val) + 5 * (k : ℝ))) / 6 ≤ 1 := by
    have : Real.exp (-(Real.log (centreScale d t.val) + 5 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ *
      centreScale d t.val :=
    mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f))
      (zero_le_one.trans (one_le_centreScale d t.val))
  exact h3 hd0 hd t θ0 hfull hR hR1 hδ hδ1 (L := L) (by linarith) f hT hTK
    (fun u hu => hP u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (end_source_le_full hd0 hd hM0 hρ hρ1 (by linarith) (by linarith) hS2) hK k hk

/-- Final arithmetic: every factor is at most `Z`, a multiple of one power of `Y`. -/
theorem full_height_arithmetic {Λ A Z κ D e T N E : ℝ} (hΛ : 0 ≤ Λ) (hZ : 1 ≤ Z) (hN : 0 ≤ N) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ Z) (hD0 : 0 ≤ D) (hD : D ≤ Z) (he0 : 0 ≤ e) (he : e ≤ Z) (hE0 : 0 ≤ E) (hE : E ≤ Z) (hT0 : 0 ≤ T)
    (hT : T ≤ Z * N) :
    κ * E ≤ (216 * Λ + |A| + 1) * Z ^ 10 ∧ Λ * T ≤ (216 * Λ + |A| + 1) * Z ^ 10 * N ∧
      Λ * ((6 * κ * E) ^ 3 * E ^ 3 * T) ≤ (216 * Λ + |A| + 1) * Z ^ 10 * N ∧
      A * D * e * (E ^ 2 * T) ≤ (216 * Λ + |A| + 1) * Z ^ 10 * N := by
  have hZ0 : 0 ≤ Z := by linarith
  have hA := abs_nonneg A
  have p {j : ℕ} (hj : j ≤ 10) : Z ^ j ≤ Z ^ 10 := pow_le_pow_right₀ hZ hj
  have hP : 0 ≤ Z ^ 10 := by positivity
  have hPN : 0 ≤ Z ^ 10 * N := by positivity
  have h1 := mul_nonneg hΛ hP
  have h2 := mul_nonneg hA hP
  have h3 := mul_nonneg hΛ hPN
  have h4 := mul_nonneg hA hPN
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : κ * E ≤ Z ^ 10 := (mul_le_mul hκ hE hE0 hZ0).trans ((by ring : Z * Z = Z ^ 2).le.trans (p (by norm_num)))
    linarith
  · have h5 : T ≤ Z ^ 10 * N :=
      hT.trans (mul_le_mul_of_nonneg_right (by simpa only [pow_one] using p (j := 1) (by norm_num)) hN)
    have := mul_le_mul_of_nonneg_left h5 hΛ
    linarith
  · have h5 : (6 * κ * E) ^ 3 * E ^ 3 * T ≤ 216 * (Z ^ 10 * N) := by
      calc _ ≤ (6 * Z * Z) ^ 3 * Z ^ 3 * (Z * N) := by gcongr
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left h5 hΛ
    linarith
  · have h5 : D * e * (E ^ 2 * T) ≤ Z ^ 10 * N := by
      calc _ ≤ Z * Z * (Z ^ 2 * (Z * N)) := by gcongr
        _ = Z ^ 5 * N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (p (by norm_num)) hN
    have h6 : 0 ≤ D * e * (E ^ 2 * T) := by positivity
    calc A * D * e * (E ^ 2 * T) = A * (D * e * (E ^ 2 * T)) := by ring
      _ ≤ |A| * (D * e * (E ^ 2 * T)) := mul_le_mul_of_nonneg_right (le_abs_self A) h6
      _ ≤ |A| * (Z ^ 10 * N) := mul_le_mul_of_nonneg_left h5 hA
      _ ≤ _ := by linarith

/-- The common majorant. -/
theorem exists_full_majorant {C B L : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hL : 0 ≤ L) (n : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {d δ t Y : ℝ}, FilledPole d → d ≤ 1 / 2 → 0 < δ → δ < 1 → 1 ≤ Y → 1 / |d| ≤ C * Y →
      filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      centreScale d t ≤ G * Y ^ (n + 10) ∧ 1 + |d|⁻¹ ≤ G * Y ^ (n + 10) ∧ Real.exp (δ * t) ≤ G * Y ^ (n + 10) ∧
        B * Y ^ n ≤ G * Y ^ (n + 10) := by
  set Q := 3 * Real.exp L * C ^ 10 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨Q + 2 * C + B, by linarith, ?_⟩
  intro d δ t Y hd0 hd hδ hδ1 hY hdY ht0 ht
  have hY0 : 0 ≤ Y := by linarith
  have hsum {g x : ℝ} {j : ℕ} (hj : j ≤ n + 10) (hg0 : 0 ≤ g) (hg : g ≤ Q + 2 * C + B) (h : x ≤ g * Y ^ j) :
      x ≤ (Q + 2 * C + B) * Y ^ (n + 10) :=
    h.trans (mul_le_mul hg (pow_le_pow_right₀ hY hj) (by positivity) (by linarith))
  have ht1 : 0 ≤ t := (filledDoublingA_nonneg hd).trans ht0
  refine ⟨hsum (g := Q) (j := 10) (by omega) hQ0 (by linarith) ?_,
    hsum (g := 2 * C) (j := 1) (by omega) (by linarith) (by linarith) ?_,
    hsum (g := Q) (j := 10) (by omega) hQ0 (by linarith) ?_,
    hsum (g := B) (j := n) (by omega) (by linarith) (by linarith) le_rfl⟩
  · exact (centreScale_le hd0 hd hL hC hY hdY ht0 ht).trans_eq (by rw [hQ]; ring)
  · rw [one_div] at hdY
    have : 1 ≤ C * Y := one_le_mul_of_one_le_of_one_le hC hY
    rw [pow_one]; linarith
  · have h1 : Real.exp (δ * t) ≤ Real.exp t := Real.exp_le_exp.mpr (mul_le_of_le_one_left ht1 hδ1.le)
    have h2 : (1 / |d|) ^ 10 ≤ (C * Y) ^ 10 := pow_le_pow_left₀ (by positivity) hdY 10
    calc _ ≤ 3 * Real.exp L * (1 / |d|) ^ 10 := h1.trans (filledDoubling_exp_truncated_bound hd0 hd ht)
      _ ≤ 3 * Real.exp L * (C * Y) ^ 10 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [hQ]; ring

/-- The three parts, bounded with one constant. -/
theorem full_height_constants {Λ1 Λ2 A C B0 L : ℝ} (hΛ1 : 1 ≤ Λ1) (hΛ2 : 1 ≤ Λ2) (hC : 1 ≤ C) (hB0 : 1 ≤ B0)
    (hL : 0 ≤ L) (n : ℕ) :
    ∃ (B : ℝ) (p : ℕ), 1 ≤ B ∧ ∀ {Y N T d δ t : ℝ} {k : ℕ}, 1 ≤ Y → 0 ≤ N → 0 ≤ T → FilledPole d → d ≤ 1 / 2 → 0 < δ →
      δ < 1 → 1 / |d| ≤ C * Y → filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      Real.exp (5 * k) ≤ B0 * Y ^ n → T ≤ B0 * Y ^ n * N →
      Real.exp (Real.log (centreScale d t) + 5 * k) ≤ B * Y ^ p ∧ Λ1 * T ≤ B * Y ^ p * N ∧
        Λ2 * ((Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6)⁻¹ ^ 3 * Real.exp (15 * k) * T) ≤
          B * Y ^ p * N ∧
        A * (1 + |d|⁻¹) * Real.exp (δ * t) * (Real.exp (10 * k) * T) ≤ B * Y ^ p * N := by
  obtain ⟨G, hG, hmaj⟩ := exists_full_majorant hC hB0 hL n
  have hA := abs_nonneg A
  refine ⟨(216 * (Λ1 + Λ2) + |A| + 1) * G ^ 10, (n + 10) * 10,
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hG), ?_⟩
  intro Y N T d δ t k hY hN hT hd0 hd hδ hδ1 hdY ht0 ht hk hTB
  obtain ⟨m1, m2, m3, m4⟩ := hmaj hd0 hd hδ hδ1 hY hdY ht0 ht
  have hκ1 := one_le_centreScale d t
  have hκ0 : 0 < centreScale d t := by linarith
  have hZ : 1 ≤ G * Y ^ (n + 10) := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hY)
  have hE0 := Real.exp_pos (5 * (k : ℝ))
  have hd1 : 0 ≤ 1 + |d|⁻¹ := by positivity
  have hTZ : T ≤ G * Y ^ (n + 10) * N := hTB.trans (mul_le_mul_of_nonneg_right m4 hN)
  have hpart := full_height_arithmetic (Λ := Λ1 + Λ2) (A := A) (by linarith) hZ hN hκ0.le m1 hd1 m2
    (Real.exp_pos (δ * t)).le m3 hE0.le (hk.trans m4) hT hTZ
  obtain ⟨r1, r2, r3, r4⟩ := hpart
  have e0 : (216 * (Λ1 + Λ2) + |A| + 1) * G ^ 10 * Y ^ ((n + 10) * 10) =
      (216 * (Λ1 + Λ2) + |A| + 1) * (G * Y ^ (n + 10)) ^ 10 := by rw [mul_pow, ← pow_mul]; ring
  have e10 : Real.exp (10 * k) = Real.exp (5 * k) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e15 : Real.exp (15 * k) = Real.exp (5 * k) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have einv : (Real.exp (-(Real.log (centreScale d t) + 5 * (k : ℝ))) / 6)⁻¹ =
      6 * centreScale d t * Real.exp (5 * k) := by
    rw [exp_centre_radius hκ1, inv_div, Real.exp_neg, div_inv_eq_mul]
  have hW : 0 ≤ (6 * centreScale d t * Real.exp (5 * k)) ^ 3 * Real.exp (5 * k) ^ 3 * T := by positivity
  rw [e0, Real.exp_add, Real.exp_log hκ0, einv, e10, e15]
  exact ⟨r1, (mul_le_mul_of_nonneg_right (by linarith) hT).trans r2,
    (mul_le_mul_of_nonneg_right (by linarith) hW).trans r3, r4⟩

/-- **The height norm of the correction for every admissible number `k` of excluded strips**: `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`,
`Y = 1 + |log R|`; here `x₁ = log (max 1 k(t₁)) + 5k`, that is, the radius is `stripRadius d t₁ k`. -/
theorem fullCorrection_height_norm_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ,
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1), t.val + 11 ≤ filledDoublingT d + L → 1 / |d| ≤ C * (1 + |Real.log R|) →
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ), B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) →
        Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
        Real.exp (Real.log (centreScale d t.val) + 5 * k) ≤ B * (1 + |Real.log R|) ^ n ∧
        fullCorrectionHeightBounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L f (Real.log (centreScale d t.val) + 5 * k)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) (B * (1 + |Real.log R|) ^ n * ‖f‖)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) := by
  have hpart := fullCorrection_annulus_part hα hα1
  obtain ⟨Λ1, hΛ1, h1⟩ := hpart
  have hpart := fullCorrection_compact_part hα hα1
  obtain ⟨Λ2, hΛ2, h2⟩ := hpart
  have hpart := fullCorrection_end_part hα hα1
  obtain ⟨A, h3⟩ := hpart
  have hpart := exists_full_lift_parameter_bounds_at hα hα1 hδ hδ1 hL hC
  obtain ⟨B1, n1, hB1', hpar⟩ := hpart
  refine ⟨B1, n1, hB1', fun {E} hE e => ?_⟩
  have hpart := hpar hE e
  obtain ⟨B0, n, hB0, hpar⟩ := hpart
  have hpart := full_height_constants (A := A δ) hΛ1 hΛ2 hC hB0 hL n
  obtain ⟨B, p, hB1, hB⟩ := hpart
  refine ⟨B, p, hB1, ?_⟩
  intro d R hd0 hd t θ0 hfull hR hR1 ht hdY f k hk1 hk2
  have ha : filledDoublingA d ≤ t.val := t.property
  have ht' : t.val ≤ filledDoublingT d + L := by linarith
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hB' : 1 ≤ B * (1 + |Real.log R|) ^ p := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hY)
  by_cases hf : f = 0
  · subst hf
    have hpart := hpar hd0 hd hR hR1 hdY one_pos ha ht' k hk1 hk2
    obtain ⟨T, K, hp, hek, hTB⟩ := hpart
    exact ⟨(hB hY zero_le_one hp.1.le hd0 hd hδ hδ1 hdY ha ht' hek hTB).1,
      fullCorrectionHeightBounds_zero hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1
        ht' (mul_nonneg (zero_le_one.trans hB') (norm_nonneg _))⟩
  have hpart := hpar hd0 hd hR hR1 hdY (norm_pos_iff.mpr hf) ha ht' k hk1 hk2
  obtain ⟨T, K, hp, hek, hTB⟩ := hpart
  have hpart := hB hY (norm_nonneg f) hp.1.le hd0 hd hδ hδ1 hdY ha ht' hek hTB
  obtain ⟨m0, m1, m2, m3⟩ := hpart
  exact ⟨m0, fullCorrectionHeightBounds_mono hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1
    m1 m2 m3 ⟨h1 hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht f k hp, h2 hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht f k hp,
      h3 hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht f k hp⟩⟩


end Steklov.Realization.Analytic
