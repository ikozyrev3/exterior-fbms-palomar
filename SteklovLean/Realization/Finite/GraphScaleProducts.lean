module

public import SteklovLean.Realization.Finite.GraphDyadicProducts
public import SteklovLean.Realization.Finite.GraphInfinityPass

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal BigOperators
namespace SteklovLean.Realization.Finite

/-- Exact product identity, retaining a first factor smaller than one. -/
theorem dyadic_rooted_product_eq (D : ℝ≥0∞) (N : ℕ) :
    (∏ n ∈ Finset.range N, (D*(16 : ℝ≥0∞)^n)^(1/(2*(2 : ℝ)^n))) =
      D^(1-1/(2 : ℝ)^N)*(16 : ℝ≥0∞)^(1-((N : ℝ)+1)/(2 : ℝ)^N) := by
  have hid : ∀ M : ℕ,
      (∏ n ∈ Finset.range M, (D*(16 : ℝ≥0∞)^n)^(1/(2*(2 : ℝ)^n))) =
        D^(∑ n ∈ Finset.range M, (1 : ℝ)/(2*2^n)) *
          (16 : ℝ≥0∞)^(∑ n ∈ Finset.range M, (n : ℝ)/(2*2^n)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul,
        ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      rw [show (M : ℝ)*(1/(2*2^M)) = (M : ℝ)/(2*2^M) by ring]
      ring
  rw [hid, dyadic_inverse_sum, dyadic_weighted_sum]

theorem graphDyadicStep_product_scale_bound (K : Set ℂ) (B C δ : ℝ) (N : ℕ) :
    (∏ n ∈ Finset.range N, graphDyadicStep K B C δ n) ≤
      16*(graphLpStepFactor K B (4*C/δ) 1)^(1-1/(2 : ℝ)^N) := by
  have hp : (∏ n ∈ Finset.range N, graphDyadicStep K B C δ n) ≤
      ∏ n ∈ Finset.range N,
        (graphLpStepFactor K B (4*C/δ) 1*(16 : ℝ≥0∞)^n)^(1/(2*(2 : ℝ)^n)) := by
    apply Finset.prod_le_prod'
    intro n _
    exact ENNReal.rpow_le_rpow (graphLpStepFactor_dyadic_bound K B C δ n) (by positivity)
  rw [dyadic_rooted_product_eq] at hp
  have ht : 1-((N : ℝ)+1)/(2 : ℝ)^N ≤ 1 := by
    have hh : 0 ≤ ((N : ℝ)+1)/(2 : ℝ)^N := by positivity
    linarith
  have hh := ENNReal.rpow_le_rpow_of_exponent_le (show (1 : ℝ≥0∞) ≤ 16 by norm_num) ht
  apply hp.trans
  simpa only [ENNReal.rpow_one, mul_comm] using mul_le_mul_right hh
    ((graphLpStepFactor K B (4*C/δ) 1)^(1-1/(2 : ℝ)^N))

theorem ennreal_dyadic_rpow_tendsto {D : ℝ≥0∞} (hDt : D ≠ (∞ : ℝ≥0∞)) :
    Tendsto (fun N : ℕ ↦ D^(1-1/(2 : ℝ)^N)) atTop (𝓝 D) := by
  have he : Tendsto (fun N : ℕ ↦ 1-1/(2 : ℝ)^N) atTop (𝓝 (1 : ℝ)) := by
    have hi : Tendsto (fun N : ℕ ↦ (1/2 : ℝ)^N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [one_div_pow, sub_zero] using tendsto_const_nhds.sub hi
  have hn (N : ℕ) : 0 ≤ 1-1/(2 : ℝ)^N := by
    have hi : (1 : ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
    have hh : 1/(2 : ℝ)^N ≤ 1 := (div_le_one (by positivity)).2 hi
    linarith
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ D.toNNReal) atTop (𝓝 D.toNNReal)).nnrpow he (Or.inr (by norm_num))
  have hc := ENNReal.continuous_coe.tendsto (D.toNNReal^ (1 : ℝ)) |>.comp hh
  change Tendsto (fun N : ℕ ↦ (↑(D.toNNReal^(1-1/(2 : ℝ)^N)) : ℝ≥0∞)) atTop
    (𝓝 (↑(D.toNNReal^(1 : ℝ)) : ℝ≥0∞)) at hc
  simpa only [ENNReal.coe_rpow_of_nonneg _ (hn _), NNReal.rpow_one, ENNReal.coe_toNNReal hDt] using hc

/-- A converging sequence of dyadic norm bounds suffices; no common
upper bound is substituted for its limit. -/
theorem ae_enorm_le_of_dyadic_norm_limit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEStronglyMeasurable u μ)
    (b : ℕ → ℝ≥0∞) (M : ℝ≥0∞) (hb : Tendsto b atTop (𝓝 M))
    (h : ∀ n : ℕ, eLpNorm u (2*(2 : ℝ≥0∞)^n) μ ≤ b n) :
    ∀ᵐ z ∂μ, ‖u z‖ₑ ≤ M := by
  apply (ae_le_const_iff_forall_gt_measure_zero (fun z ↦ ‖u z‖ₑ) M).2
  intro t ht
  by_cases htinf : t = (∞ : ℝ≥0∞)
  · subst t
    have he : {z | (∞ : ℝ≥0∞) ≤ ‖u z‖ₑ} = ∅ := by ext z; simp
    rw [he, measure_empty]
  obtain ⟨c, hMc, hct⟩ := exists_between ht
  have hc : ∀ᶠ n in atTop, b n ≤ c :=
    (hb.eventually (Iio_mem_nhds hMc)).mono (fun _ hn ↦ le_of_lt hn)
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le ht)
  have hratio : t⁻¹*c < 1 := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl ht0) (Or.inl htinf), one_mul]
    exact hct
  have hpoint : ∀ᶠ n : ℕ in atTop, μ {z | t ≤ ‖u z‖ₑ} ≤ (t⁻¹*c)^(2*2^n) := by
    filter_upwards [hc] with n hn
    have hp0 : 2*(2 : ℝ≥0∞)^n ≠ 0 := by positivity
    have hptop : 2*(2 : ℝ≥0∞)^n ≠ (∞ : ℝ≥0∞) := by finiteness
    have hh := meas_ge_le_mul_pow_eLpNorm_enorm (μ := μ) (f := u) (ε := t)
      hp0 hptop ht0
      (by intro hh; exact (htinf hh).elim)
    have hexp : (2*(2 : ℝ≥0∞)^n).toReal = (2*2^n : ℕ) := by simp
    have hbnd := ENNReal.rpow_le_rpow ((h n).trans hn)
      (show 0 ≤ (2*(2 : ℝ≥0∞)^n).toReal from ENNReal.toReal_nonneg)
    have hi := hh.trans (mul_le_mul_right hbnd (t⁻¹^((2*(2 : ℝ≥0∞)^n).toReal)))
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, hexp, ENNReal.rpow_natCast] at hi
    exact hi
  have hlim := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hratio).comp graph_dyadic_exponents_tendsto
  exact le_antisymm (ge_of_tendsto hlim hpoint) bot_le

theorem eLpNorm_top_le_of_dyadic_norm_limit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEStronglyMeasurable u μ)
    (b : ℕ → ℝ≥0∞) (M : ℝ≥0∞) (hb : Tendsto b atTop (𝓝 M))
    (h : ∀ n : ℕ, eLpNorm u (2*(2 : ℝ≥0∞)^n) μ ≤ b n) :
    eLpNorm u ∞ μ ≤ M := by
  rw [eLpNorm_exponent_top hu]
  exact eLpNormEssSup_le_of_ae_enorm_bound (ae_enorm_le_of_dyadic_norm_limit μ u hu b M hb h)

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


