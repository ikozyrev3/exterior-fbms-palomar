module

public import SteklovLean.Realization.Analytic.CutLogSeed
public import SteklovLean.Realization.Analytic.LogPoleAnnularSource
public import SteklovLean.Realization.Analytic.MixedPoles
public import SteklovLean.Realization.Analytic.PatchPeriodization

@[expose] public section

/-! For lem:sheet: the height norm of the monopole of a half centre on the sheet with all holes. -/

noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_76123c16_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The radial cutoff of the logarithmic seed, as a function on the plane. -/
def planeCut (z : ℝ × ℝ) : ℝ := filledRadialCutoffProfile (planeNorm z)

theorem planeCut_contDiff : ContDiff ℝ ∞ planeCut := by
  have hc : Continuous planeNorm := (Complex.equivRealProdCLM.symm.continuous).norm
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  rcases lt_or_ge (planeNorm z) 1 with h | h
  · refine contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with w hw
    exact filledRadialCutoffProfile_inner ((abs_of_nonneg (norm_nonneg _ : 0 ≤ planeNorm w)).trans_le (le_of_lt hw))
  · have hz : Complex.equivRealProdCLM.symm z ≠ 0 := norm_pos_iff.mp (one_pos.trans_le h)
    have h1 : ContDiffAt ℝ ∞ planeNorm z :=
      (contDiffAt_norm ℝ hz).comp z Complex.equivRealProdCLM.symm.contDiff.contDiffAt
    exact filledRadialCutoffProfile.contDiff.contDiffAt.comp z h1

theorem planeCut_zero {z : ℝ × ℝ} (hz : 2 < planeNorm z) : planeCut z = 0 := filledRadialCutoffProfile_outer hz.le

theorem logPoleComplexSeed_eq_planeCut {z : ℝ × ℝ} (hz : 0 < planeNorm z) :
    logPoleComplexSeed ⟨z.1, z.2⟩ = planeCut z * (Real.log (z.1 ^ 2 + z.2 ^ 2) / 2) := by
  rw [logPoleComplexSeed_radial _ (norm_pos_iff.mp hz), log_planeNorm]
  unfold logPoleRadialSeed filledRadialCutoffDerivative
  rw [iteratedDeriv_zero]
  rfl

section
variable {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
include hd0 hd

theorem boundaryScale_bounds {t : ℝ} (ht : t = filledDoublingA d) :
    1 / 2 ≤ filledDoublingScale d t ∧ filledDoublingScale d t ≤ 1 := by
  rw [ht, filledDoublingScale_boundary hd0 hd]
  exact ⟨filledDoublingC_lower hd, (filledDoublingC_upper hd0).trans (by norm_num)⟩

omit hd0 hd in
theorem logPolePhysicalPeriodizedSeed_eq_tsum (t : Ici (filledDoublingA d)) (c : ℝ) (p : ℝ × ℝ) :
    logPolePhysicalPeriodizedSeed t c p = ∑' m : ℤ, logPoleComplexSeed ⟨filledDoublingScale d t.val * (p.1 - t.val),
      filledDoublingScale d t.val * (p.2 - c) + (m : ℝ) * (2 * Real.pi * filledDoublingScale d t.val)⟩ := by
  unfold logPolePhysicalPeriodizedSeed physicalCentrePeriodization verticalPeriodization
  refine tsum_congr fun m => congrArg logPoleComplexSeed ?_
  apply Complex.ext <;> simp

/-- In log-polar coordinates near its own centre the seed is `log λ - x`. -/
theorem halfSeed_own (t : Ici (filledDoublingA d)) (ht : t.val = filledDoublingA d) (c : ℝ) {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    logPolePhysicalPeriodizedSeed t c (centrePolar t.val c z) = Real.log (filledDoublingScale d t.val) - z.1 := by
  obtain ⟨hk1, hk2⟩ := boundaryScale_bounds hd0 hd ht
  rw [logPolePhysicalPeriodizedSeed_eq_tsum]
  set k := filledDoublingScale d t.val with hk
  have hk0 : 0 < k := by linarith
  have he := Real.exp_pos (-z.1)
  have he1 : Real.exp (-z.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr0 : 0 < k * Real.exp (-z.1) := by positivity
  have hr1 : k * Real.exp (-z.1) ≤ 1 := mul_le_one₀ hk2 he.le he1
  have e1 : (centrePolar t.val c z).1 - t.val = Real.exp (-z.1) * Real.cos z.2 := add_sub_cancel_left _ _
  have e2 : (centrePolar t.val c z).2 - c = Real.exp (-z.1) * Real.sin z.2 := add_sub_cancel_left _ _
  rw [e1, e2, tsum_eq_single 0]
  · have hn : ‖(⟨k * (Real.exp (-z.1) * Real.cos z.2), k * (Real.exp (-z.1) * Real.sin z.2) +
        ((0 : ℤ) : ℝ) * (2 * Real.pi * k)⟩ : ℂ)‖ = k * Real.exp (-z.1) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change √((k * (Real.exp (-z.1) * Real.cos z.2)) ^ 2 + (k * (Real.exp (-z.1) * Real.sin z.2) +
        ((0 : ℤ) : ℝ) * (2 * Real.pi * k)) ^ 2) = _
      have e : (k * (Real.exp (-z.1) * Real.cos z.2)) ^ 2 + (k * (Real.exp (-z.1) * Real.sin z.2) +
          ((0 : ℤ) : ℝ) * (2 * Real.pi * k)) ^ 2 = (k * Real.exp (-z.1)) ^ 2 := by
        push_cast
        linear_combination (k * Real.exp (-z.1)) ^ 2 * Real.sin_sq_add_cos_sq z.2
      rw [e, Real.sqrt_sq hr0.le]
    rw [logPoleComplexSeed_radial _ (norm_pos_iff.mp (hn ▸ hr0)), hn]
    unfold logPoleRadialSeed filledRadialCutoffDerivative
    rw [iteratedDeriv_zero, filledRadialCutoffProfile_inner (by rwa [abs_of_pos hr0]), one_mul,
      Real.log_mul hk0.ne' he.ne', Real.log_exp]
    ring
  · intro m hm
    refine logPoleComplexSeed_zero_outer _ (le_trans ?_ (Complex.abs_im_le_norm _))
    change 2 ≤ |k * (Real.exp (-z.1) * Real.sin z.2) + (m : ℝ) * (2 * Real.pi * k)|
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h1 : |k * (Real.exp (-z.1) * Real.sin z.2)| ≤ k := by
      rw [abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos he]
      exact mul_le_of_le_one_right hk0.le (mul_le_one₀ he1 (abs_nonneg _) (Real.abs_sin_le_one _))
    have h2 : 6 * k ≤ |(m : ℝ) * (2 * Real.pi * k)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * k)]
      have h3 : 6 * k ≤ 2 * Real.pi * k := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hk0.le
      exact h3.trans (le_mul_of_one_le_left (by positivity) hm1)
    have h4 := abs_sub_abs_le_abs_sub ((m : ℝ) * (2 * Real.pi * k)) (-(k * (Real.exp (-z.1) * Real.sin z.2)))
    rw [abs_neg, sub_neg_eq_add, add_comm ((m : ℝ) * _)] at h4
    linarith

end

/-- The seed at distance at least `κ` from its centre. -/
theorem halfSeed_away {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {d : ℝ}, FilledRange d → d ≤ 1 / 2 →
    ∀ (t : Ici (filledDoublingA d)), t.val = filledDoublingA d → ∀ (c : ℝ) {κ : ℝ}, 0 < κ → κ ≤ 1 →
      PatchC2Bound α {p | κ ≤ holeDist t.val c p} (logPolePhysicalPeriodizedSeed t c) (A * (κ⁻¹) ^ 3) := by
  obtain ⟨A, hA, h⟩ := cutLog_full hα1 planeCut_contDiff (X := 2) (by norm_num) (fun z => planeCut_zero)
  refine ⟨48 * A, by positivity, fun {d} hd0 hd t ht c {κ} hκ hκ1 => ?_⟩
  obtain ⟨hk1, hk2⟩ := boundaryScale_bounds hd0 hd ht
  have hk0 : 0 < filledDoublingScale d t.val := by linarith
  obtain ⟨J, hJ, hb, hz⟩ := h (half_pos hκ) (by linarith)
  have hL : 3 ≤ 2 * Real.pi * filledDoublingScale d t.val := by nlinarith [Real.pi_gt_three]
  have hB : 0 ≤ A * ((κ / 2)⁻¹) ^ 3 := by positivity
  have hp := PatchC2Full.periodization hL hJ hb hB fun i z _ hz2 => hz i z (by linarith [abs_snd_le_planeNorm z])
  have hmem (p : ℝ × ℝ) (hp : κ ≤ holeDist t.val c p) (m : ℤ) : κ / 2 ≤ planeNorm
      (periodShift (2 * Real.pi * filledDoublingScale d t.val) m (axisAffine
        (-(filledDoublingScale d t.val * t.val), -(filledDoublingScale d t.val * c))
        (filledDoublingScale d t.val, filledDoublingScale d t.val) p)) := by
    have h1 := hp.trans (holeDist_le_image t.val c p m)
    have e : planeNorm (periodShift (2 * Real.pi * filledDoublingScale d t.val) m (axisAffine
        (-(filledDoublingScale d t.val * t.val), -(filledDoublingScale d t.val * c))
        (filledDoublingScale d t.val, filledDoublingScale d t.val) p)) =
        filledDoublingScale d t.val * ‖(⟨p.1 - t.val, p.2 - c + (m : ℝ) * (2 * Real.pi)⟩ : ℂ)‖ := by
      rw [← abs_of_pos hk0, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hk0]
      unfold planeNorm
      congr 1
      apply Complex.ext
      · simp [periodShift, axisAffine]; ring
      · simp [periodShift, axisAffine]; ring
    rw [e]
    nlinarith
  have h1 := (hp.bound.comp_axisAffine hα1 (by positivity) (D' := {p | κ ≤ holeDist t.val c p})
    (b := (-(filledDoublingScale d t.val * t.val), -(filledDoublingScale d t.val * c)))
    (h := (filledDoublingScale d t.val, filledDoublingScale d t.val)) (H := 1) le_rfl
    (by rwa [abs_of_pos hk0]) (by rwa [abs_of_pos hk0]) fun p hp m => hmem p hp m)
  refine (h1.mono (le_of_eq ?_)).congr fun p hp => ?_
  · rw [inv_div, div_eq_mul_inv]
    ring
  · rw [logPolePhysicalPeriodizedSeed_eq_tsum]
    refine tsum_congr fun m => ?_
    have h2 := logPoleComplexSeed_eq_planeCut ((half_pos hκ).trans_le (hmem p hp m))
    refine h2.symm.trans (congrArg logPoleComplexSeed ?_)
    apply Complex.ext
    · simp [periodShift, axisAffine]; ring
    · simp [periodShift, axisAffine]; ring

/-- `|x|` on an annulus `s ≤ e^{-x} ≤ 1`. -/
theorem abs_le_of_annulus {s x : ℝ} (hs : 0 < s) (h1 : s ≤ Real.exp (-x)) (h2 : Real.exp (-x) ≤ 1) :
    0 ≤ x ∧ |x| ≤ |Real.log s| := by
  have h0 : 0 ≤ x := by linarith [Real.exp_le_one_iff.mp h2]
  have h3 := Real.log_le_log hs h1
  rw [Real.log_exp] at h3
  refine ⟨h0, ?_⟩
  rw [abs_of_nonneg h0]
  linarith [neg_abs_le (Real.log s)]

/-- **The seed of a half centre in the height norm.** -/
theorem halfSeed_sheet_height {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {ι : Type*} {δ d S : ℝ} (_ : FilledRange d) (_ : d ≤ 1 / 2) (τ c Sh κ : ι → ℝ) (hτ : ∀ j, filledDoublingA d ≤ τ j),
      (∀ i j, i ≠ j → ∀ p, g ≤ holeDist (τ i) (c i) p + holeDist (τ j) (c j) p) → (∀ j, κ j ≤ g / 4) →
      ∀ i, τ i = filledDoublingA d → 0 < κ i → 0 < Sh i → filledDoublingA d + 4 ≤ S →
        SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S (logPolePhysicalPeriodizedSeed ⟨τ i, hτ i⟩ (c i))
          (A * (((κ i)⁻¹) ^ 3 + |Real.log (Sh i)|)) := by
  obtain ⟨A, hA, h⟩ := halfSeed_away hα1
  have hG : 0 ≤ ((g / 2)⁻¹) ^ 3 := by positivity
  refine ⟨A + 120 * (A * ((g / 2)⁻¹) ^ 3) + 2, by positivity, ?_⟩
  intro ι δ d S hd0 hd τ c Sh κ hτ hgap hκ i hi hκi hSh hS
  have hi1 : 1 ≤ ((κ i)⁻¹) ^ 3 := one_le_pow₀ ((one_le_inv₀ hκi).mpr ((hκ i).trans (by linarith)))
  have hl := abs_nonneg (Real.log (Sh i))
  set Q := ((κ i)⁻¹) ^ 3 with hQ
  set l := |Real.log (Sh i)| with hld
  have hQl : 0 ≤ Q + l := by linarith
  have a1 : 0 ≤ A * (Q + l) := mul_nonneg hA hQl
  have a2 : 0 ≤ 120 * (A * ((g / 2)⁻¹) ^ 3) * (Q + l) := by positivity
  have hsplit : (A + 120 * (A * ((g / 2)⁻¹) ^ 3) + 2) * (Q + l) =
      A * (Q + l) + 120 * (A * ((g / 2)⁻¹) ^ 3) * (Q + l) + 2 * (Q + l) := by ring
  refine ⟨fun j => ?_, ?_, 0, fun _ => 0, ?_, fun p hp => ?_, patchC2Bound_zero.mono (by rw [hsplit]; linarith)⟩
  · have hz (z : ℝ × ℝ) (hz : Real.exp (-z.1) ≤ κ j) : 0 ≤ z.1 := by
      linarith [Real.exp_le_one_iff.mp (hz.trans ((hκ j).trans (by linarith : g / 4 ≤ 1)))]
    by_cases hij : i = j
    · subst hij
      obtain ⟨hk1, hk2⟩ := boundaryScale_bounds hd0 hd hi
      have hlog : |Real.log (filledDoublingScale d (τ i))| ≤ 1 := by
        have hk0 : 0 < filledDoublingScale d (τ i) := by linarith
        have h1 := Real.log_le_sub_one_of_pos hk0
        have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hk0)
        rw [Real.log_inv] at h2
        have h3 : (filledDoublingScale d (τ i))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hk0 (by norm_num)]; linarith
        rw [abs_le]
        constructor <;> linarith
      refine ((patchC2Bound_affine (b := Real.log (filledDoublingScale d (τ i))) hl fun z hz' =>
        (abs_le_of_annulus hSh hz'.2.1 (hz'.2.2.trans ((hκ i).trans (by linarith)))).2).mono ?_).congr fun z hz' =>
        (halfSeed_own hd0 hd ⟨τ i, hτ i⟩ hi (c i) (hz z hz'.2.2)).symm
      rw [hsplit]
      linarith
    · refine ((h hd0 hd ⟨τ i, hτ i⟩ hi (c i) (half_pos hg) (by linarith)).restrict
        (D' := {p | filledDoublingA d ≤ p.1 ∧ dist p (τ j, c j) ≤ g / 4}) fun p hp => ?_).comp_centrePolar hα1
        (by positivity) (convex_halfDisk _ _ _ _) (fun z hz' => hz z hz'.2.2)
        (fun z hz' => mapsTo_halfDisk hz'.1 (hz'.2.2.trans (hκ j))) |>.mono ?_
      · have h7 := holeDist_le_plane (c := c j) (hτ j) hp.1
        have h8 := hgap i j hij p
        have h9 := hp.2
        change g / 2 ≤ holeDist (τ i) (c i) p
        linarith
      · rw [hsplit]
        have h1 : 120 * (A * ((g / 2)⁻¹) ^ 3) * 1 ≤ 120 * (A * ((g / 2)⁻¹) ^ 3) * (Q + l) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
  · refine ((h hd0 hd ⟨τ i, hτ i⟩ hi (c i) hκi ((hκ i).trans (by linarith))).restrict fun p hp => hp.2.2 i).mono ?_
    rw [hsplit]
    have h1 : A * Q ≤ A * (Q + l) := mul_le_mul_of_nonneg_left (by linarith) hA
    linarith
  · rw [abs_zero, hsplit]
    linarith
  · have hp' : S ≤ p.1 := hp
    rw [logPolePhysicalPeriodizedSeed_far hd0 hd ⟨τ i, hτ i⟩ (c i) p (by change τ i + 4 ≤ p.1; linarith)]
    simp

/-- **Height norm of the monopole of a half centre.** `B` and `n` depend only on `α`, `δ`, `C`, `g`, `E` and `e`; the radius of
the own annulus is `stripRadius d (τ i) k` for an arbitrary `k` with `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`. -/
theorem halfPole_sheet_height {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC : 1 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {ι : Type*} {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (τ c Sh : ι → ℝ)
      (hτ : ∀ j, filledDoublingA d ≤ τ j), (∀ j, τ j ≤ filledDoublingT d + 1) →
      (∀ i j, i ≠ j → ∀ p, g ≤ holeDist (τ i) (c i) p + holeDist (τ j) (c j) p) → ∀ (hR : 0 < R) (hR1 : R ≤ 1),
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ i, τ i = filledDoublingA d → 0 < Sh i →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
        ∀ κ : ι → ℝ, κ i = stripRadius d (τ i) k → (∀ j, κ j ≤ g / 4) →
          SheetHeightBound α δ (filledDoublingA d) τ c Sh κ (filledDoublingT d + 12)
            (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 ⟨τ i, hτ i⟩ (c i) hR hR1)
            (B * ((1 + |Real.log R|) ^ n + |Real.log (Sh i)|)) := by
  obtain ⟨B1, n1, hB1, h⟩ := logPoleCorrection_sheet_height hα hα1 hδ hδ1 hC hg hg1
  obtain ⟨A, hA, h'⟩ := halfSeed_sheet_height (α := α) hα1.le hg hg1
  refine ⟨B1, n1, hB1, fun {E} hE e => ?_⟩
  obtain ⟨B0, n0, hB0, h⟩ := h hE e
  obtain ⟨B, hBd⟩ : ∃ B, B = B0 + 3 * Real.exp 1 * C ^ 10 * E := ⟨_, rfl⟩
  have hBE : 0 ≤ 3 * Real.exp 1 * C ^ 10 * E := by positivity
  have hB : 1 ≤ B := by linarith
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB
  refine ⟨B + A * B ^ 3, 3 * (n0 + (10 + e)), by nlinarith [mul_nonneg hA (zero_le_one.trans hB3)], ?_⟩
  intro ι d R hd0 hd τ c Sh hτ hT hgap hR hR1 hdY i hi hSh k hk1 hk2 κ hκ hκg
  have hY1 : 1 ≤ 1 + |Real.log R| := by linarith [abs_nonneg (Real.log R)]
  have h4 := h hd0 hd τ c Sh hτ hT hgap hR hR1 hdY i hi k hk1 hk2 κ hκ hκg
  have h3 := stripRadius_inv_le hd0 hd hC hY1 hdY (hτ i) (hT i) hk2
  have h1 := stripRadius_pos d (τ i) k
  set Y := 1 + |Real.log R| with hY
  set n := n0 + (10 + e) with hn
  have hB00 : 0 < B := by linarith
  have h3' : (stripRadius d (τ i) k)⁻¹ ≤ B * Y ^ n :=
    h3.trans (mul_le_mul (by linarith) (pow_le_pow_right₀ hY1 (by omega)) (by positivity) hB00.le)
  have h4' : B0 * Y ^ n0 ≤ B * Y ^ (3 * n) :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hY1 (by omega)) (by positivity) hB00.le
  have hAB : 0 ≤ A * B ^ 3 := by positivity
  have hl := abs_nonneg (Real.log (Sh i))
  refine ((h' hd0.le hd τ c Sh κ hτ hgap hκg i hi (hκ ▸ h1) hSh ?_).sub h4).mono ?_
  · have := hT i
    have hτi := hτ i
    have h5 := doublingA_le_T hd0 hd
    linarith
  · have h5 : ((κ i)⁻¹) ^ 3 ≤ B ^ 3 * Y ^ (3 * n) := by
      rw [hκ]
      calc _ ≤ (B * Y ^ n) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr h1.le) h3' 3
        _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n 3]
    have h6 : |Real.log (Sh i)| ≤ B ^ 3 * |Real.log (Sh i)| := le_mul_of_one_le_left hl hB3
    calc _ ≤ A * (B ^ 3 * Y ^ (3 * n) + B ^ 3 * |Real.log (Sh i)|) + B * Y ^ (3 * n) := by gcongr
      _ ≤ A * (B ^ 3 * Y ^ (3 * n) + B ^ 3 * |Real.log (Sh i)|) + B * Y ^ (3 * n) + B * |Real.log (Sh i)| :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by ring


end Steklov.Realization.Analytic
