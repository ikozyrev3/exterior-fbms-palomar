module

public import SteklovLean.Realization.Finite.ReflectionDecayJets
public import SteklovLean.Realization.Finite.SelfForceCriticalLimit

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Asymptotics
namespace SteklovLean.Realization.Finite

/-- Genuine smoothness of the ORIGINAL reflection series on its original
far-height domain, derived from every proved actual derivative exchange. -/
theorem selfForceReflectionSeries_contDiffOn_far {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffOn ℝ ∞ (selfForceReflectionSeries c) (Ioi (Real.artanh c + 1)) := by
  have hW (m : ℕ) (t : ℝ) (ht : t ∈ Ioi (Real.artanh c + 1)) :
      HasDerivAt (iteratedDerivWithin m (selfForceReflectionSeries c) (Ioi (Real.artanh c + 1)))
        (selfForceReflectionJetSeries (m + 1) c t) t := by
    apply (selfForceReflectionJetSeries_hasDerivAt m hc hc1 ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hy]
    exact selfForceReflectionSeries_iteratedDeriv_eq m hc hc1 hy
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv (n := (⊤ : ℕ∞)) isOpen_Ioi.uniqueDiffOn).mpr
  exact ⟨fun m _ t ht => (hW m t ht).continuousAt.continuousWithinAt,
    fun m _ t ht => (hW m t ht).differentiableAt.differentiableWithinAt⟩

/-- Every actual derivative of an original affine radial factor is
uniformly bounded on its source far tail, including derivative order zero. -/
theorem radialAffineFactor_iteratedDeriv_bound (m : ℕ) {a b t : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ (9 / 4 : ℝ)) (ht : 1 ≤ t - a) :
    |iteratedDeriv m (fun s : ℝ => s - a + b) t| ≤ 4 * (1 + t - a) := by
  cases m with
  | zero =>
    change |t - a + b| ≤ _
    rw [abs_of_nonneg (by linarith : 0 ≤ t - a + b)]
    linarith
  | succ m =>
    have he : deriv (fun s : ℝ => s - a + b) = (fun _ : ℝ => (1 : ℝ)) := by
      funext y
      exact (((hasDerivAt_id y).sub_const a).add_const b).deriv
    rw [iteratedDeriv_succ', he, iteratedDeriv_const]
    split_ifs <;> norm_num <;> linarith

/-- ALL actual derivatives of the ORIGINAL affine/sech-squared finite
part have derived C_m*(1+t-t0)*exp(-2*(t-t0)) bounds, uniformly in c. -/
theorem selfForceFiniteProduct_iteratedDeriv_far_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1 / 2 : ℝ) ≤ c → c < 1 → ∀ t : ℝ,
      1 ≤ t - Real.artanh c →
      |iteratedDeriv m (fun s => (s - Real.artanh c + c⁻¹ + 1 / 4) * radialSech s ^ 2) t| ≤
        C * (1 + t - Real.artanh c) * Real.exp (-2 * (t - Real.artanh c)) := by
  have hAll := radialSech_sq_iteratedDeriv_exp_bound
  choose A hA hAbound using hAll
  let B := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * 4 * A (m - i)
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i _
    have hh := hA (m - i)
    positivity
  refine ⟨B + 1, by linarith, ?_⟩
  intro c hc hc1 t ht
  have hcpos : 0 < c := by linarith
  have ht0 := Real.artanh_nonneg hcpos.le
  have hinv0 : 0 < c⁻¹ := inv_pos.mpr hcpos
  have hinv : c⁻¹ ≤ (2 : ℝ) := (inv_le_iff_one_le_mul₀ hcpos).mpr (by linarith)
  have hp : 0 ≤ 1 + t - Real.artanh c := by linarith
  have hF : ContDiff ℝ ∞ (fun s : ℝ => s - Real.artanh c + c⁻¹ + 1 / 4) := by fun_prop
  have hG : ContDiff ℝ ∞ (fun s : ℝ => radialSech s ^ 2) := by fun_prop
  change |iteratedDeriv m ((fun s : ℝ => s - Real.artanh c + c⁻¹ + 1 / 4) *
    (fun s : ℝ => radialSech s ^ 2)) t| ≤ _
  rw [iteratedDeriv_mul (hF.contDiffAt.of_le (by simp)) (hG.contDiffAt.of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), |(m.choose i : ℝ) *
        iteratedDeriv i (fun s : ℝ => s - Real.artanh c + c⁻¹ + 1 / 4) t *
        iteratedDeriv (m - i) (fun s : ℝ => radialSech s ^ 2) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * 4 * A (m - i)) *
        ((1 + t - Real.artanh c) * Real.exp (-2 * t)) := by
      apply Finset.sum_le_sum
      intro i _
      have hAi := hA (m - i)
      have hAff : |iteratedDeriv i (fun s : ℝ => s - Real.artanh c + c⁻¹ + 1 / 4) t| ≤
          4 * (1 + t - Real.artanh c) := by
        have he : (fun s : ℝ => s - Real.artanh c + c⁻¹ + 1 / 4) =
            (fun s : ℝ => s - Real.artanh c + (c⁻¹ + 1 / 4)) := by funext s; ring
        rw [he]
        exact radialAffineFactor_iteratedDeriv_bound i (by linarith) (by linarith) ht
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ ((m.choose i : ℝ) * (4 * (1 + t - Real.artanh c))) * (A (m - i) * Real.exp (-2 * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAff (Nat.cast_nonneg _)) (hAbound (m - i) t)
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = B * (1 + t - Real.artanh c) * Real.exp (-2 * t) := by
      rw [← Finset.sum_mul]
      dsimp [B]
      ring
    _ ≤ (B + 1) * (1 + t - Real.artanh c) * Real.exp (-2 * (t - Real.artanh c)) := by
      have he : Real.exp (-2 * t) ≤ Real.exp (-2 * (t - Real.artanh c)) := Real.exp_le_exp.mpr (by linarith)
      have hp : 0 ≤ 1 + t - Real.artanh c := by linarith
      calc
        _ ≤ B * (1 + t - Real.artanh c) * Real.exp (-2 * (t - Real.artanh c)) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg hB hp)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) hp) (Real.exp_pos _).le

/-- Exact decomposition of the ORIGINAL R1 as genuine finite profiles
minus its original reflection series, on the full source c range. -/
theorem selfForceR1_eq_finite_sub_reflection {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    selfForceR1 c = (fun t => (1 - radialW t) -
      (t - Real.artanh c + c⁻¹ + 1 / 4) * radialSech t ^ 2 - selfForceReflectionSeries c t) := by
  funext t
  unfold selfForceR1 selfForceReflectionSeries
  rw [greenFirstKernel_diagonal hc hc1]
  ring

/-- Genuine C-infinity regularity of the COMPLETE original R1 on the
far tail, derived from actual all-orders reflected-series differentiation. -/
theorem selfForceR1_contDiffOn_far {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffOn ℝ ∞ (selfForceR1 c) (Ioi (Real.artanh c + 1)) := by
  rw [selfForceR1_eq_finite_sub_reflection hc hc1]
  have hF : ContDiff ℝ ∞ (fun t => (1 - radialW t) -
      (t - Real.artanh c + c⁻¹ + 1 / 4) * radialSech t ^ 2) := by fun_prop
  exact hF.contDiffOn.sub (selfForceReflectionSeries_contDiffOn_far hc hc1)

/-- EVERY actual height derivative of the COMPLETE ORIGINAL R1 has its
source far-height bound with a derived order-only constant, uniform in c. -/
theorem selfForceR1_iteratedDeriv_far_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1 / 2 : ℝ) ≤ c → c < 1 → ∀ t : ℝ,
      Real.artanh c + 1 < t → |iteratedDeriv m (selfForceR1 c) t| ≤
        C * (1 + t - Real.artanh c) * Real.exp (-2 * (t - Real.artanh c)) := by
  obtain ⟨A,hA,hAbound⟩ := one_sub_radialW_iteratedDeriv_exp_bound m
  obtain ⟨B,hB,hBbound⟩ := selfForceFiniteProduct_iteratedDeriv_far_bound m
  obtain ⟨D,hD,hDbound⟩ := selfForceReflectionSeries_iteratedDeriv_far_bound m
  refine ⟨A + B + D + 1, by positivity, ?_⟩
  intro c hc hc1 t ht
  have hcpos : 0 < c := by linarith
  have ht0 := Real.artanh_nonneg hcpos.le
  have hW : ContDiff ℝ ∞ (fun s : ℝ => 1 - radialW s) := by fun_prop
  have hG : ContDiff ℝ ∞ (fun s : ℝ => (s - Real.artanh c + c⁻¹ + 1 / 4) * radialSech s ^ 2) := by fun_prop
  have hF : ContDiff ℝ ∞ ((fun s : ℝ => 1 - radialW s) -
      (fun s : ℝ => (s - Real.artanh c + c⁻¹ + 1 / 4) * radialSech s ^ 2)) := hW.sub hG
  rw [selfForceR1_eq_finite_sub_reflection hcpos hc1]
  change |iteratedDeriv m (((fun s => 1 - radialW s) -
    (fun s => (s - Real.artanh c + c⁻¹ + 1 / 4) * radialSech s ^ 2)) - selfForceReflectionSeries c) t| ≤ _
  rw [iteratedDeriv_sub (hF.contDiffAt.of_le (by simp))
    (((selfForceReflectionSeries_contDiffOn_far hcpos hc1).contDiffAt (Ioi_mem_nhds ht)).of_le (by simp)),
    iteratedDeriv_sub (hW.contDiffAt.of_le (by simp)) (hG.contDiffAt.of_le (by simp))]
  have h1 : Real.exp (-2 * t) ≤ (1 + t - Real.artanh c) * Real.exp (-2 * (t - Real.artanh c)) := by
    have he := Real.exp_le_exp.mpr (show -2 * t ≤ -2 * (t - Real.artanh c) by linarith)
    nlinarith [Real.exp_pos (-2 * (t - Real.artanh c))]
  have h2 : Real.exp (-4 * (t - Real.artanh c)) ≤ (1 + t - Real.artanh c) * Real.exp (-2 * (t - Real.artanh c)) := by
    have he := Real.exp_le_exp.mpr (show -4 * (t - Real.artanh c) ≤ -2 * (t - Real.artanh c) by linarith)
    nlinarith [Real.exp_pos (-2 * (t - Real.artanh c))]
  have htri := abs_sub
    (iteratedDeriv m (fun s => 1 - radialW s) t -
      iteratedDeriv m (fun s => (s - Real.artanh c + c⁻¹ + 1 / 4) * radialSech s ^ 2) t)
    (iteratedDeriv m (selfForceReflectionSeries c) t)
  have htri2 := abs_sub (iteratedDeriv m (fun s => 1 - radialW s) t)
    (iteratedDeriv m (fun s => (s - Real.artanh c + c⁻¹ + 1 / 4) * radialSech s ^ 2) t)
  nlinarith [hAbound t, hBbound c hc hc1 t (by linarith), hDbound c hcpos hc1 t ht,
    mul_le_mul_of_nonneg_left h1 hA.le, mul_le_mul_of_nonneg_left h2 hD.le,
    mul_pos (show 0 < 1 + t - Real.artanh c by linarith) (Real.exp_pos (-2 * (t - Real.artanh c)))]

/-- The source error at EVERY derivative order, with one order-only
constant and explicit compact-offset dependence. Actual moving heights
are PROVED eventually in the original strict far tail, simultaneously. -/
theorem selfForceR1_allOrders_critical_eventually_uniform_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x : ℝ, |x| ≤ M → Real.artanh (realizationCriticalParameter d) + 1 < realizationCriticalHeight d + x ∧
        |iteratedDeriv m (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d + x)| ≤
          (C * (1 + M) * Real.exp (2 * M)) * (1 + realizationCriticalHeight d) * d ^ (20 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := selfForceR1_iteratedDeriv_far_bound m
  refine ⟨C,hC, ?_⟩
  intro M hM
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), M + 2 ≤ 10 * Real.log (1 / d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(M + 2) / 10)] with d hd
    rw [one_div, Real.log_inv]
    linarith
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds, hlog] with d hd0 hdhalf hdlog
  intro x hx
  obtain ⟨hxlow,hxhigh⟩ := abs_le.mp hx
  have hc := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0, by linarith⟩)).2
  have ht0 : 0 ≤ Real.artanh (realizationCriticalParameter d) := Real.artanh_nonneg (Real.sqrt_nonneg _)
  have hgap : realizationCriticalHeight d + x - Real.artanh (realizationCriticalParameter d) =
      10 * Real.log (1 / d) + x := by unfold realizationCriticalHeight; ring
  have hfar : Real.artanh (realizationCriticalParameter d) + 1 < realizationCriticalHeight d + x := by
    unfold realizationCriticalHeight
    linarith
  refine ⟨hfar, ?_⟩
  have hh := hbound (realizationCriticalParameter d) hc hc1 (realizationCriticalHeight d + x) hfar
  have hT : 0 ≤ realizationCriticalHeight d := by unfold realizationCriticalHeight; linarith
  have hcoef : 1 + 10 * Real.log (1 / d) + x ≤ (1 + M) * (1 + realizationCriticalHeight d) := by
    have he : realizationCriticalHeight d = Real.artanh (realizationCriticalParameter d) + 10 * Real.log (1 / d) := rfl
    nlinarith [mul_nonneg hM hT]
  have hexp : Real.exp (-2 * x) ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by linarith)
  rw [show 1 + (realizationCriticalHeight d + x) - Real.artanh (realizationCriticalParameter d) =
      1 + (realizationCriticalHeight d + x - Real.artanh (realizationCriticalParameter d)) by ring,
    realizationCriticalHeight_exp_shift hd0 x, hgap] at hh
  calc
    _ ≤ C * (1 + (10 * Real.log (1 / d) + x)) * (d ^ (20 : ℕ) * Real.exp (-2 * x)) := hh
    _ = C * d ^ (20 : ℕ) * ((1 + 10 * Real.log (1 / d) + x) * Real.exp (-2 * x)) := by ring
    _ ≤ C * d ^ (20 : ℕ) * (((1 + M) * (1 + realizationCriticalHeight d)) * Real.exp (2 * M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)) (by positivity)
    _ = _ := by ring


/-- EVERY actual R1 derivative converges uniformly on each bounded set
of source moving offsets, with the original logarithmic height retained. -/
theorem selfForceR1_allOrders_critical_uniform_limit (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun d : ℝ => fun x : ℝ =>
      iteratedDeriv m (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d + x))
      (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (Icc (-M) M) := by
  obtain ⟨C,hC,hbound⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound m
  let B := C * (1 + M) * Real.exp (2 * M)
  have hscale : Tendsto (fun d : ℝ => B * (1 + realizationCriticalHeight d) * d ^ (20 : ℕ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_assoc, mul_zero] using realizationCriticalHeight_weighted_tendsto_zero.const_mul B
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  filter_upwards [hbound M hM, hscale.eventually_lt_const hepsilon] with d hd hsmall
  intro x hx
  simp only [dist_zero_left, Real.norm_eq_abs]
  exact lt_of_le_of_lt (hd x (abs_le.mpr hx)).2 hsmall

theorem selfForceR1_allOrders_critical_compact_uniform_limit (m : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun d : ℝ => fun x : ℝ =>
      iteratedDeriv m (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d + x))
      (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) K := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_abs.continuousOn
  apply (selfForceR1_allOrders_critical_uniform_limit m (le_max_right M 0)).mono
  intro x hx
  exact abs_le.mp ((hM (mem_image_of_mem abs hx)).trans (le_max_left M 0))

/-- The ACTUAL source moving-coordinate derivatives converge at ALL
orders, by the genuine translation identity for iterated differentiation. -/
theorem selfForceR1_critical_offset_allOrders_compact_uniform_limit (m : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun d : ℝ => iteratedDeriv m (fun x : ℝ =>
      selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d + x)))
      (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) K := by
  apply (selfForceR1_allOrders_critical_compact_uniform_limit m hK).congr
  filter_upwards [] with d
  intro x _
  exact (congrFun (iteratedDeriv_comp_const_add m (selfForceR1 (realizationCriticalParameter d))
    (realizationCriticalHeight d)) x).symm

end SteklovLean.Realization.Finite


