module

public import SteklovLean.Realization.Analytic.SheetForwardBound

@[expose] public section

/-! The drift and the potential of the conjugated Jacobi operator, and the scale function `𝔯/λ` of the paper, satisfy the hypotheses of the
forward estimate. The constant of the coefficients does not depend on `d`; the constants of the scale are polynomial in those of `𝔯`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_08bd942f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem three_lt_scale_of_le {d S t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hS : filledDoublingA d ≤ S) (hS3 : 3 < filledDoublingScale d S)
    (ht : S ≤ t) : 3 < filledDoublingScale d t := by
  have h1 := (filledDoublingScale_sq_bounds hd0 hd hS ht hS ht).1
  have h2 := filledDoublingScale_pos hd0 hd (hS.trans ht)
  nlinarith

/-- The logarithmic weight vanishes near every point with `λ > 3`. -/
theorem eventually_globalLogWeight_eq_zero {d t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (ht : 3 < filledDoublingScale d t) :
    filledDoublingGlobalLogWeight d =ᶠ[𝓝 t] fun _ => 0 := by
  have hc : Continuous (filledDoublingScale d) := by unfold filledDoublingScale; fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with s hs
  rw [filledDoublingGlobalLogWeight_eq_profile hd0 hd]
  refine articleOmegaLogProfile_end ?_
  have h1 : (3 : ℝ) ^ 2 ≤ filledDoublingRadiusSq d s := by
    unfold filledDoublingRadiusSq
    nlinarith [sq_nonneg (filledDoublingHeight d s)]
  have h2 := Real.log_le_log (by norm_num) h1
  rw [Real.log_pow] at h2
  unfold filledDoublingLogRadius
  push_cast at h2
  linarith

theorem globalDrift_end {d t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (ht : 3 < filledDoublingScale d t) : filledDoublingGlobalDrift d t = 0 := by
  unfold filledDoublingGlobalDrift
  rw [(eventually_globalLogWeight_eq_zero hd0 hd ht).deriv_eq]
  simp

theorem globalPotential_end {d t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (ht : 3 < filledDoublingScale d t) :
    filledDoublingGlobalPotential d t = 2 * neckPotential t := by
  have h := eventually_globalLogWeight_eq_zero hd0 hd ht
  unfold filledDoublingGlobalPotential
  rw [h.deriv.deriv_eq, h.deriv_eq]
  simp

/-- The constant of the coefficients. -/
def flatCoefficientSize : ℝ := filledDoublingGlobalDriftSize + filledDoublingGlobalDriftLipschitzSize + filledDoublingGlobalPotentialSize +
  filledDoublingGlobalPotentialLipschitzSize + 128

theorem lipschitz_of_deriv_bound {f : ℝ → ℝ} {a L : ℝ} (hf : Differentiable ℝ f) (hL : ∀ t, a ≤ t → |deriv f t| ≤ L) {t s : ℝ} (ht : a ≤ t)
    (hs : a ≤ s) : |f t - f s| ≤ L * |t - s| := by
  simpa only [Real.norm_eq_abs] using (convex_Ici a).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (C := L)
    (fun x _ => hf x) (fun x hx => hL x hx) (mem_Ici.mpr hs) (mem_Ici.mpr ht)

/-- **The coefficients of the conjugated Jacobi operator.** -/
theorem flatCoefficients_global {d δ S : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS0 : 0 ≤ S)
    (hS : filledDoublingA d ≤ S) (hS3 : 3 < filledDoublingScale d S) :
    FlatCoefficients δ (filledDoublingA d) S flatCoefficientSize (filledDoublingGlobalDrift d) (filledDoublingGlobalPotential d) := by
  have n1 := filledDoublingGlobalDriftSize_nonneg
  have n2 := filledDoublingGlobalDriftLipschitzSize_nonneg
  have n3 := filledDoublingGlobalPotentialSize_nonneg
  have n4 := filledDoublingGlobalPotentialLipschitzSize_nonneg
  have db := (contDiff_filledDoublingGlobalDrift hd0 hd).differentiable (by simp)
  have dV := (contDiff_filledDoublingGlobalPotential hd0 hd).differentiable (by simp)
  have h3 {t : ℝ} (ht : S ≤ t) := three_lt_scale_of_le hd0 hd hS hS3 ht
  have hq (t : ℝ) (ht : 0 ≤ t) : |neckPotential t| ≤ 4 * Real.exp (-δ * t) := by
    have h := neckPotential_weighted_bound (by linarith : δ ≤ 2) ht
    have e : |neckPotential t| = Real.exp (-δ * t) * (Real.exp (δ * t) * |neckPotential t|) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [e, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  refine ⟨by unfold flatCoefficientSize; linarith, fun t ht => (abs_filledDoublingGlobalDrift_le hd0 hd ht).trans ?_,
    fun t ht => (abs_filledDoublingGlobalPotential_le hd0 hd ht).trans ?_, fun t s ht hs => ?_, fun t s ht hs => ?_,
    fun t ht => globalDrift_end hd0 hd (h3 ht), fun t ht => ?_, fun t s ht hs hts => ?_⟩
  · change filledDoublingGlobalDriftSize ≤ _
    unfold flatCoefficientSize
    linarith
  · change filledDoublingGlobalPotentialSize ≤ _
    unfold flatCoefficientSize
    linarith
  · refine (lipschitz_of_deriv_bound db (fun t ht => abs_deriv_filledDoublingGlobalDrift_le hd0 hd ht) ht hs).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    change filledDoublingGlobalDriftLipschitzSize ≤ _
    unfold flatCoefficientSize
    linarith
  · refine (lipschitz_of_deriv_bound dV (fun t ht => abs_deriv_filledDoublingGlobalPotential_le hd0 hd ht) ht hs).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    change filledDoublingGlobalPotentialLipschitzSize ≤ _
    unfold flatCoefficientSize
    linarith
  · rw [globalPotential_end hd0 hd (h3 ht), abs_mul, abs_two]
    have h1 := hq t (hS0.trans ht)
    have h2 : 8 * Real.exp (-δ * t) ≤ flatCoefficientSize * Real.exp (-δ * t) :=
      mul_le_mul_of_nonneg_right (by unfold flatCoefficientSize; linarith) (Real.exp_pos _).le
    linarith
  · rw [globalPotential_end hd0 hd (h3 ht), globalPotential_end hd0 hd (h3 hs)]
    have hm : S ≤ min t s := le_min ht hs
    have hder (x : ℝ) : HasDerivAt (fun x => 2 * neckPotential x) (2 * (-2 * zeroField x * neckPotential x)) x :=
      ((hasDerivAt_neckPotential x).const_mul 2).congr_deriv (by ring)
    have hbd (x : ℝ) (hx : min t s ≤ x) : |deriv (fun x => 2 * neckPotential x) x| ≤ 128 * Real.exp (-δ * t) := by
      rw [(hder x).deriv]
      have hz : |zeroField x| ≤ 1 := by unfold zeroField; exact (Real.abs_tanh_lt_one x).le
      have h1 := hq x (hS0.trans (hm.trans hx))
      have h2 : Real.exp (-δ * x) ≤ 3 * Real.exp (-δ * t) := by
        have h4 : t - 1 ≤ x := by
          have : t - 1 ≤ min t s := le_min (by linarith) (by linarith [(abs_le.mp hts).2])
          linarith
        have h5 : Real.exp (-δ * x) ≤ Real.exp 1 * Real.exp (-δ * t) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        exact h5.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le)
      have h6 : |2 * (-2 * zeroField x * neckPotential x)| = 4 * (|zeroField x| * |neckPotential x|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_neg, abs_two]
        ring
      have h7 : |zeroField x| * |neckPotential x| ≤ |neckPotential x| := mul_le_of_le_one_left (abs_nonneg _) hz
      rw [h6]
      linarith [Real.exp_pos (-δ * t)]
    refine (lipschitz_of_deriv_bound (fun x => (hder x).differentiableAt) hbd (min_le_left t s) (min_le_right t s)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold flatCoefficientSize; linarith) (Real.exp_pos _).le) (abs_nonneg _)

/-- **The scale function `𝔯/λ` of the paper** as an upper scale on the open sheet. -/
theorem IsPregluingSheetScale.isUpperScale {ι : Type*} {d S C K r1 Λ0 Lm : ℝ} {τ c Sh : ι → ℝ}
    {𝔯 : FilledCylinder (filledDoublingA d) → ℝ} (h : IsPregluingSheetScale d τ c Sh S C K r1 Λ0 𝔯) (hd0 : FilledRange d)
    (hd : d ≤ 1 / 2) (hS : filledDoublingA d ≤ S) (hSh : ∀ j, 0 < Sh j) (hτ : ∀ j, filledDoublingA d ≤ τ j) (hτS : ∀ j, τ j + 1 ≤ S) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hr0 : 0 < r1) (hr1 : r1 ≤ 1) (hΛ0 : 0 ≤ Λ0) (hLm : 1 ≤ Lm)
    (hL : ∀ t, filledDoublingA d ≤ t → t ≤ S → filledDoublingScale d t ≤ Lm) :
    IsUpperScale (filledDoublingA d) S τ c Sh (2 * C * Lm + 2 * K / r1) (2 * Lm * Λ0 + 2 * (K + C * Lm))
      (fun p => 𝔯 (sheetJetPoint (filledDoublingA d) p) / filledDoublingScale d p.1) := by
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < Lm := by linarith
  have hKr : 2 * K ≤ 2 * K / r1 := le_div_self (by linarith) hr0 hr1
  have hCL : 1 ≤ C * Lm := one_le_mul_of_one_le_of_one_le hC hLm
  have hdist {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) (j : ι) :
      centreDist (τ j) (c j) (sheetJetPoint (filledDoublingA d) p) = holeDist (τ j) (c j) p := centreDist_sheetJetPoint (τ j) (c j) hp
  have hfst {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) : (sheetJetPoint (filledDoublingA d) p).1.val = p.1 := halfLineRetraction_eq hp
  have hend {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) (hpS : S ≤ p.1) :
      𝔯 (sheetJetPoint (filledDoublingA d) p) / filledDoublingScale d p.1 = 1 := by
    rw [h.ends _ (by rw [hfst hp]; exact hpS), hfst hp]
    exact div_self (filledDoublingScale_pos hd0 hd hp).ne'
  -- division by `λ ≥ 1/2`
  have hdiv {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) {x y : ℝ} (hx : x ≤ y) (hy : 0 ≤ y) : x / filledDoublingScale d p.1 ≤ 2 * y := by
    have h1 := filledDoublingScale_ge_half hd0 hd hp
    rw [div_le_iff₀ (filledDoublingScale_pos hd0 hd hp)]
    nlinarith
  have near {p : ℝ × ℝ} (hp : p ∈ openSheet (filledDoublingA d) τ c Sh) {j : ι} (hj : holeDist (τ j) (c j) p ≤ r1) :
      𝔯 (sheetJetPoint (filledDoublingA d) p) / filledDoublingScale d p.1 ≤ 2 * C * Lm * holeDist (τ j) (c j) p := by
    have h1 := (h.near j (sheetJetPoint (filledDoublingA d) p) (fun i => by rw [hdist hp.1.le]; exact (hp.2 i).le) (by rw [hdist hp.1.le]; exact hj)).2.2
    rw [hdist hp.1.le] at h1
    have h2 := hL _ (hτ j) (by linarith [hτS j])
    have h3 : 0 ≤ holeDist (τ j) (c j) p := (hSh j).le.trans (hp.2 j).le
    refine (hdiv hp.1.le (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) hC0.le)) (by positivity)).trans (le_of_eq ?_)
    ring
  have far {p : ℝ × ℝ} (hp : p ∈ openSheet (filledDoublingA d) τ c Sh) (hj : ∀ j, r1 < holeDist (τ j) (c j) p) :
      𝔯 (sheetJetPoint (filledDoublingA d) p) / filledDoublingScale d p.1 ≤ 2 * K := by
    rcases le_total p.1 S with hpS | hpS
    · exact hdiv hp.1.le (h.between _ (by rw [hfst hp.1.le]; exact hpS) fun j => by rw [hdist hp.1.le]; exact (hj j).le).2 hK0.le
    · rw [hend hp.1.le hpS]
      linarith
  have hCL0 : 0 ≤ 2 * C * Lm := by positivity
  have hKr0 : 0 ≤ 2 * K / r1 := by positivity
  refine ⟨by linarith, by positivity, fun p hp => ?_, fun p hp => ?_, fun p hp i => ?_, fun p hpS => ?_, fun p hp q hq => ?_⟩
  · refine div_pos ?_ (filledDoublingScale_pos hd0 hd hp.1.le)
    by_cases hj : ∃ j, holeDist (τ j) (c j) p ≤ r1
    · obtain ⟨j, hj⟩ := hj
      have h1 := (h.near j (sheetJetPoint (filledDoublingA d) p) (fun i => by rw [hdist hp.1.le]; exact (hp.2 i).le)
        (by rw [hdist hp.1.le]; exact hj)).2.1
      rw [hdist hp.1.le] at h1
      exact (mul_pos (inv_pos.mpr hC0) (mul_pos (filledDoublingScale_pos hd0 hd (hτ j)) ((hSh j).trans (hp.2 j)))).trans_le h1
    · push Not at hj
      rcases le_total p.1 S with hpS | hpS
      · exact (inv_pos.mpr hK0).trans_le (h.between _ (by rw [hfst hp.1.le]; exact hpS) fun j => by rw [hdist hp.1.le]; exact (hj j).le).1
      · rw [h.ends _ (by rw [hfst hp.1.le]; exact hpS), hfst hp.1.le]
        exact filledDoublingScale_pos hd0 hd hp.1.le
  · by_cases hj : ∃ j, holeDist (τ j) (c j) p ≤ r1
    · obtain ⟨j, hj⟩ := hj
      have h1 := (near hp hj).trans (mul_le_of_le_one_right hCL0 (hj.trans hr1))
      linarith
    · push Not at hj
      have := far hp hj
      linarith
  · have h0 : 0 ≤ holeDist (τ i) (c i) p := (hSh i).le.trans (hp.2 i).le
    have hs (x : ℝ) (hx : x ≤ 2 * C * Lm * holeDist (τ i) (c i) p ∨ x ≤ 2 * K / r1 * holeDist (τ i) (c i) p) :
        x ≤ (2 * C * Lm + 2 * K / r1) * holeDist (τ i) (c i) p := by
      rw [add_mul]
      rcases hx with hx | hx
      · linarith [mul_nonneg hKr0 h0]
      · linarith [mul_nonneg hCL0 h0]
    refine hs _ ?_
    rcases le_or_gt (holeDist (τ i) (c i) p) r1 with hi | hi
    · exact Or.inl (near hp hi)
    · by_cases hj : ∃ j, holeDist (τ j) (c j) p ≤ r1
      · obtain ⟨j, hj⟩ := hj
        exact Or.inl ((near hp hj).trans (mul_le_mul_of_nonneg_left (hj.trans hi.le) hCL0))
      · push Not at hj
        refine Or.inr ((far hp hj).trans ?_)
        rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
        exact mul_le_mul_of_nonneg_left hi.le (by positivity)
  · exact hend (hS.trans hpS) hpS
  · have h1 := (h.isMixScale hd0 hd hτ (fun j => by linarith [hτS j]) hC hK hr1 hΛ0 hLm hL).lipschitz (sheetJetPoint (filledDoublingA d) p)
      (sheetJetPoint (filledDoublingA d) q) (fun j => by rw [hdist hp.1.le]; exact (hp.2 j).le) (fun j => by rw [hdist hq.1.le]; exact (hq.2 j).le)
    rw [hfst hp.1.le, hfst hq.1.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (dist_cylinderPoint_le hp.1.le hq.1.le) (by positivity))


end Steklov.Realization.Analytic
