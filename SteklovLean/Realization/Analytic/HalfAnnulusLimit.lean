module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! For the uniqueness part of lem:sheet: the gradient of a radial cutoff around a half hole converges to the measure on the
half circle. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

/-- The radial derivative of the cutoff `s((r - R)/ε)`. -/
def shellWeight (R ε r : ℝ) : ℝ := deriv Real.smoothTransition ((r - R) / ε) / ε

theorem smoothTransition_deriv_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) : deriv Real.smoothTransition x = 0 := by
  rcases hx with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [Real.smoothTransition.zero_of_nonpos h]
    exact Real.smoothTransition.nonneg y
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [Real.smoothTransition.one_of_one_le h]
    exact Real.smoothTransition.le_one y

section
variable {R ε : ℝ}

theorem shellWeight_continuous (R ε : ℝ) : Continuous (shellWeight R ε) :=
  (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)).comp
    ((continuous_id.sub continuous_const).div_const ε)).div_const ε

theorem shellWeight_zero (hε : 0 < ε) {r : ℝ} (hr : r ≤ R ∨ R + ε ≤ r) : shellWeight R ε r = 0 := by
  unfold shellWeight
  rw [smoothTransition_deriv_zero, zero_div]
  exact hr.imp (fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le) fun h => (one_le_div hε).mpr (by linarith)

theorem shellCutoff_hasDerivAt (R ε r : ℝ) :
    HasDerivAt (fun r => Real.smoothTransition ((r - R) / ε)) (shellWeight R ε r) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r - R) / ε) (1 / ε) r := ((hasDerivAt_id r).sub_const R).div_const ε
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((r - R) / ε)) ((r - R) / ε) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h := h2.comp r h1
  rw [mul_one_div] at h
  exact h

theorem shellWeight_integral (hε : 0 < ε) : ∫ r in R..(R + ε), shellWeight R ε r = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => shellCutoff_hasDerivAt R ε r)
    ((shellWeight_continuous R ε).intervalIntegrable _ _)]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith)),
    Real.smoothTransition.zero_of_nonpos (by simp), sub_zero]

theorem smoothTransition_monotone_deriv (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem shellWeight_nonneg (hε : 0 < ε) (r : ℝ) : 0 ≤ shellWeight R ε r :=
  div_nonneg (smoothTransition_monotone_deriv _) hε.le

end

/-- The shell weights converge to the point mass at `R`. -/
theorem shellWeight_tendsto {R R0 : ℝ} (hR : R < R0) {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Icc R R0)) :
    Tendsto (fun ε => ∫ r in R..(R + ε), shellWeight R ε r * Φ r) (𝓝[>] 0) (𝓝 (Φ R)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hΦ R ⟨le_rfl, hR.le⟩) (η / 2) (by positivity)
  refine ⟨min δ (R0 - R), lt_min hδ (by linarith), fun ε hε hd => ?_⟩
  have hε : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε, lt_min_iff] at hd
  have hsub : uIcc R (R + ε) ⊆ Icc R R0 := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_right (by linarith [hd.2])
  have hw := shellWeight_continuous R ε
  have i1 : IntervalIntegrable (fun r => shellWeight R ε r * Φ r) volume R (R + ε) :=
    (hw.continuousOn.mul (hΦ.mono hsub)).intervalIntegrable
  have i2 : IntervalIntegrable (fun r => shellWeight R ε r * Φ R) volume R (R + ε) :=
    (hw.mul continuous_const).intervalIntegrable _ _
  have e : (∫ r in R..(R + ε), shellWeight R ε r * Φ r) - Φ R = ∫ r in R..(R + ε), shellWeight R ε r * (Φ r - Φ R) := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_mul_const, shellWeight_integral hε, one_mul]
  rw [Real.dist_eq, e]
  have hle : ‖∫ r in R..(R + ε), shellWeight R ε r * (Φ r - Φ R)‖ ≤ ∫ r in R..(R + ε), shellWeight R ε r * (η / 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Eventually.of_forall fun r hr => ?_)
      ((hw.mul continuous_const).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shellWeight_nonneg hε r)]
    refine mul_le_mul_of_nonneg_left ?_ (shellWeight_nonneg hε r)
    have := h (x := r) ⟨hr.1.le, by linarith [hr.2, hd.2]⟩ (by
      rw [Real.dist_eq, abs_of_pos (by linarith [hr.1])]
      linarith [hr.2, hd.1])
    rw [Real.dist_eq] at this
    exact this.le
  rw [intervalIntegral.integral_mul_const, shellWeight_integral hε, one_mul] at hle
  rw [Real.norm_eq_abs] at hle
  linarith

/-- The closed half annulus. -/
def halfAnnulus (R R0 : ℝ) : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ R ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ √(z.1 ^ 2 + z.2 ^ 2) ≤ R0}

theorem polar_radius {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : √((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by
  rw [show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ, Real.sqrt_sq hr]

theorem polar_mem_halfAnnulus {R R0 r φ : ℝ} (hR : 0 ≤ R) (hr : r ∈ Icc R R0) (hφ : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    (r * Real.cos φ, r * Real.sin φ) ∈ halfAnnulus R R0 := by
  have h0 := hR.trans hr.1
  refine ⟨mul_nonneg h0 (Real.cos_nonneg_of_mem_Icc hφ), ?_, ?_⟩ <;> simp only [polar_radius h0]
  · exact hr.1
  · exact hr.2

/-- The mean over half circles, continuous up to the inner radius. -/
theorem halfCircle_integral_continuousOn {R R0 : ℝ} (hR : 0 ≤ R) (hR0 : R ≤ R0) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (halfAnnulus R R0)) :
    ContinuousOn (fun r => r * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), F (r * Real.cos φ, r * Real.sin φ)) (Icc R R0) := by
  have hπ : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let G : ℝ × ℝ → ℝ := fun q => F ((projIcc R R0 hR0 q.1 : ℝ) * Real.cos (projIcc _ _ hπ q.2 : ℝ),
    (projIcc R R0 hR0 q.1 : ℝ) * Real.sin (projIcc _ _ hπ q.2 : ℝ))
  have c1 : Continuous fun q : ℝ × ℝ => (projIcc R R0 hR0 q.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have c2 : Continuous fun q : ℝ × ℝ => (projIcc _ _ hπ q.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  have hG : Continuous G := hF.comp_continuous
    ((c1.mul (Real.continuous_cos.comp c2)).prodMk (c1.mul (Real.continuous_sin.comp c2)))
    fun q => polar_mem_halfAnnulus hR (projIcc R R0 hR0 q.1).2 (projIcc _ _ hπ q.2).2
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun r φ => G (r, φ)) hG (-(Real.pi / 2)) (Real.pi / 2)
  refine (continuousOn_id.mul h.continuousOn).congr fun r hr => ?_
  refine congrArg (r * ·) (intervalIntegral.integral_congr fun φ hφ => ?_)
  rw [uIcc_of_le hπ] at hφ
  simp only [G]
  rw [projIcc_of_mem hR0 hr, projIcc_of_mem hπ hφ]

/-- The shell integral in polar coordinates. -/
theorem halfShell_polar {R R0 ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : R + ε ≤ R0) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (halfAnnulus R R0)) :
    ∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight R ε (√(z.1 ^ 2 + z.2 ^ 2)) * F z =
      ∫ r in R..(R + ε), shellWeight R ε r *
        (r * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), F (r * Real.cos φ, r * Real.sin φ)) := by
  have hπ := Real.pi_pos
  have hms : MeasurableSet {z : ℝ × ℝ | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
  let H : ℝ × ℝ → ℝ := fun p => p.1 * (shellWeight R ε p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
  let B : Set (ℝ × ℝ) := Ioo R (R + ε) ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hBm : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hBt : B ⊆ polarCoord.target := by
    intro p hp
    rw [polarCoord_target]
    exact ⟨hR.trans hp.1.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  rw [← integral_indicator hms, ← integral_comp_polarCoord_symm]
  have e1 : ∫ p in polarCoord.target, p.1 • ({z : ℝ × ℝ | 0 < z.1}.indicator
      (fun z => shellWeight R ε (√(z.1 ^ 2 + z.2 ^ 2)) * F z) (polarCoord.symm p)) =
        ∫ p in polarCoord.target, B.indicator H p := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [polarCoord_target] at hp
    have hr : 0 < p.1 := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hB : p ∈ B
    · rw [indicator_of_mem hB, indicator_of_mem]
      · simp only [H, polar_radius hr.le]
      · exact mul_pos hr (Real.cos_pos_of_mem_Ioo hB.2)
    · rw [indicator_of_notMem hB]
      by_cases hc : 0 < p.1 * Real.cos p.2
      · rw [indicator_of_mem (by exact hc)]
        simp only [polar_radius hr.le]
        have hcos : 0 < Real.cos p.2 := (mul_pos_iff_of_pos_left hr).mp hc
        have hφ : p.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor
          · by_contra hn
            have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -p.2) (by linarith [not_lt.mp hn]) (by linarith [hp.2.1])
            rw [Real.cos_neg] at this
            linarith
          · by_contra hn
            have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := p.2) (by linarith [not_lt.mp hn]) (by linarith [hp.2.2])
            linarith
        have hrB : p.1 ≤ R ∨ R + ε ≤ p.1 := by
          by_contra hn
          rw [not_or, not_le, not_le] at hn
          exact hB ⟨hn, hφ⟩
        rw [shellWeight_zero hε hrB, zero_mul, mul_zero]
      · rw [indicator_of_notMem (by exact hc), mul_zero]
  rw [e1, setIntegral_indicator hBm, inter_eq_self_of_subset_right hBt]
  have hHc : ContinuousOn H (Icc R (R + ε) ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine continuousOn_fst.mul (((shellWeight_continuous R ε).comp_continuousOn continuousOn_fst).mul
      (hF.comp ?_ fun p hp => polar_mem_halfAnnulus hR.le ⟨hp.1.1, hp.1.2.trans hεR⟩ hp.2))
    fun_prop
  have hi : IntegrableOn H B (volume.prod volume) :=
    (hHc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have e2 : ∫ p in B, H p = ∫ r in Ioo R (R + ε), ∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), H (r, φ) :=
    setIntegral_prod H hi
  rw [e2, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp only [H]
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, integral_const_mul, integral_const_mul]
  ring

/-- **The shell around a half hole converges to the half circle.** -/
theorem halfShell_tendsto {R R0 : ℝ} (hR : 0 < R) (hR0 : R < R0) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (halfAnnulus R R0)) :
    Tendsto (fun ε => ∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight R ε (√(z.1 ^ 2 + z.2 ^ 2)) * F z) (𝓝[>] 0)
      (𝓝 (R * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), F (R * Real.cos φ, R * Real.sin φ))) := by
  refine (shellWeight_tendsto hR0 (halfCircle_integral_continuousOn hR.le hR0.le hF)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R0 - R by linarith)] with ε hε
  exact (halfShell_polar hR hε.1 (by linarith [hε.2]) hF).symm


end Steklov.Realization.Analytic
