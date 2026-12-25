module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The function `F_α(z) = ∑_{n ≥ 1} zⁿ/(n+α) = ∫₀¹ x^α z/(1-xz) dx`, `α > -1`. It is holomorphic
off `[1,∞)` and satisfies `z F' + α F = z/(1-z)`. The boundary pole fields of def:poles are
combinations of `F_{c-ĉ}` and `F_{c+ĉ}` at `z = exp(-(t-t₀) + i(θ-ϑ))`. -/

noncomputable section
open scoped Topology Interval
namespace Steklov.Realization.Analytic
open Set Filter MeasureTheory Complex

/-- `ℂ ∖ [1,∞)`. -/
def articleLerchDomain : Set ℂ := {z | 1 - z ∈ slitPlane}

theorem isOpen_articleLerchDomain : IsOpen articleLerchDomain :=
  isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

theorem articleLerchDomain_segment {z : ℂ} (hz : z ∈ articleLerchDomain) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 1 - (x : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have h := mem_slitPlane_iff.mp hz
  simp only [sub_re, one_re, sub_im, one_im, re_ofReal_mul, im_ofReal_mul] at h ⊢
  rcases hx.1.eq_or_lt with h0 | h0
  · left; rw [← h0]; norm_num
  · rcases h with h | h
    · left; nlinarith [hx.2]
    · right
      have : z.im ≠ 0 := fun e => h (by rw [e, sub_zero])
      simpa using ⟨h0.ne', this⟩

/-- `F_α`. -/
def articleLerch (α : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ((x ^ α : ℝ) : ℂ) * (z / (1 - (x : ℂ) * z))

theorem rpow_int {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun x : ℝ => ((x ^ α : ℝ) : ℂ)) volume 0 1 :=
  let h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hα
  ⟨h.1.ofReal, h.2.ofReal⟩

theorem meas {f : ℝ → ℂ} (h : IntervalIntegrable f volume 0 1) :
    AEStronglyMeasurable f (volume.restrict (Ι (0 : ℝ) 1)) := by
  rw [uIoc_of_le zero_le_one]; exact h.1.aestronglyMeasurable

theorem kernel_cont {z : ℂ} (hz : z ∈ articleLerchDomain) (k : ℕ) :
    ContinuousOn (fun x : ℝ => (1 - (x : ℂ) * z)⁻¹ ^ k) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact (ContinuousOn.inv₀ (by fun_prop) fun x hx =>
    slitPlane_ne_zero (articleLerchDomain_segment hz hx)).pow k

theorem int1 {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ articleLerchDomain) :
    IntervalIntegrable (fun x : ℝ => ((x ^ α : ℝ) : ℂ) * (z / (1 - (x : ℂ) * z))) volume 0 1 := by
  refine (rpow_int hα).mul_continuousOn ?_
  refine ((continuousOn_const (c := z)).mul (kernel_cont hz 1)).congr fun x _ => ?_
  change z / _ = z * _
  simp only [pow_one, div_eq_mul_inv]

theorem int2 {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ articleLerchDomain) :
    IntervalIntegrable (fun x : ℝ => ((x ^ α : ℝ) : ℂ) * (1 - (x : ℂ) * z)⁻¹ ^ 2) volume 0 1 :=
  (rpow_int hα).mul_continuousOn (kernel_cont hz 2)

/-- Near a point of the domain the denominators are uniformly bounded below. -/
theorem lower_bound {z₀ : ℂ} (hz : z₀ ∈ articleLerchDomain) :
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ z ∈ Metric.ball z₀ r, z ∈ articleLerchDomain ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ‖(1 - (x : ℂ) * z)⁻¹ ^ 2‖ ≤ A := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_articleLerchDomain z₀ hz
  have hsub' : Metric.closedBall z₀ (r / 2) ⊆ articleLerchDomain :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hK : IsCompact (Metric.closedBall z₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℂ × ℝ => (1 - (p.2 : ℂ) * p.1)⁻¹ ^ 2)
      (Metric.closedBall z₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (ContinuousOn.inv₀ (by fun_prop) fun p hp =>
      slitPlane_ne_zero (articleLerchDomain_segment (hsub' hp.1) hp.2)).pow 2
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨r / 2, max A 0, by linarith, le_max_right _ _, fun z hz' =>
    ⟨hsub' (Metric.ball_subset_closedBall hz'), fun x hx =>
      (hA (z, x) ⟨Metric.ball_subset_closedBall hz', hx⟩).trans (le_max_left _ _)⟩⟩

theorem articleLerch_hasDerivAt {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ articleLerchDomain) :
    HasDerivAt (articleLerch α)
      (∫ x in (0 : ℝ)..1, ((x ^ α : ℝ) : ℂ) * (1 - (x : ℂ) * z)⁻¹ ^ 2) z := by
  obtain ⟨r, A, hr, hA, hb⟩ := lower_bound hz
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (x : ℝ) => ((x ^ α : ℝ) : ℂ) * (z / (1 - (x : ℂ) * z)))
    (F' := fun z (x : ℝ) => ((x ^ α : ℝ) : ℂ) * (1 - (x : ℂ) * z)⁻¹ ^ 2)
    (bound := fun x : ℝ => ‖((x ^ α : ℝ) : ℂ)‖ * A) (Metric.ball_mem_nhds z hr) ?_
    (int1 hα hz) (meas (int2 hα hz)) ?_ ((rpow_int hα).norm.mul_const A) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z hr] with y hy
    exact meas (int1 hα (hb y hy).1)
  · refine Eventually.of_forall fun x hx y hy => ?_
    rw [uIoc_of_le zero_le_one] at hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hb y hy).2 x ⟨hx.1.le, hx.2⟩) (norm_nonneg _)
  · refine Eventually.of_forall fun x hx y hy => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have h0 := slitPlane_ne_zero (articleLerchDomain_segment (hb y hy).1 ⟨hx.1.le, hx.2⟩)
    have d := ((hasDerivAt_id y).div (((hasDerivAt_id y).const_mul (x : ℂ)).const_sub 1)
      h0).const_mul ((x ^ α : ℝ) : ℂ)
    refine d.congr_deriv ?_
    simp only [id]
    field_simp
    ring

theorem articleLerch_differentiableOn {α : ℝ} (hα : -1 < α) :
    DifferentiableOn ℂ (articleLerch α) articleLerchDomain := fun _ hz =>
  (articleLerch_hasDerivAt hα hz).differentiableAt.differentiableWithinAt

/-- `F_α` is smooth over `ℂ` off the slit. -/
theorem articleLerch_contDiffAt {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ articleLerchDomain)
    {n : WithTop ℕ∞} : ContDiffAt ℂ n (articleLerch α) z :=
  ((articleLerch_differentiableOn hα).analyticAt
    (isOpen_articleLerchDomain.mem_nhds hz)).contDiffAt


/-- The power series of `F_α` in the unit disk. -/
theorem articleLerch_hasSum {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1 + α)) (articleLerch α z) := by
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 1 + α := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  let G : ℕ → ℝ → ℂ := fun n x => ((x ^ (α + n) : ℝ) : ℂ) * z ^ (n + 1)
  have hexp : ∀ n : ℕ, -1 < α + n := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  have hint : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, x ^ (α + n) = ((n : ℝ) + 1 + α)⁻¹ := fun n => by
    rw [integral_rpow (Or.inl (hexp n)), Real.one_rpow, Real.zero_rpow (by linarith [hexp n])]
    rw [sub_zero, one_div]; congr 1; ring
  have h1 : ∀ n, Integrable (G n) (volume.restrict (Ioc (0 : ℝ) 1)) := fun n =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (rpow_int (hexp n))).mul_const _
  have h2 : ∀ n, ∫ x in Ioc (0 : ℝ) 1, ‖G n x‖ = ((n : ℝ) + 1 + α)⁻¹ * ‖z‖ ^ (n + 1) := fun n => by
    rw [← hint n, intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [G, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  have h3 : Summable fun n => ∫ x in Ioc (0 : ℝ) 1, ‖G n x‖ := by
    simp only [h2]
    refine Summable.of_nonneg_of_le (fun n => by have := hpos n; positivity) (fun n => ?_)
      (((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖z‖).mul_left (1 + α)⁻¹)
    rw [← pow_succ]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) ?_) (by positivity)
    have := n.cast_nonneg (α := ℝ); linarith
  have k := hasSum_integral_of_summable_integral_norm h1 h3
  have e1 : ∀ n, ∫ x in Ioc (0 : ℝ) 1, G n x = z ^ (n + 1) / ((n : ℂ) + 1 + α) := fun n => by
    simp only [G]
    rw [integral_mul_const, integral_complex_ofReal, ← intervalIntegral.integral_of_le zero_le_one, hint n]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  have e2 : ∫ x in Ioc (0 : ℝ) 1, ∑' n, G n x = articleLerch α z := by
    rw [articleLerch, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hxz : ‖(x : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      nlinarith [hx.2, norm_nonneg z]
    have g := ((hasSum_geometric_of_norm_lt_one hxz).mul_left (((x ^ α : ℝ) : ℂ) * z))
    refine Eq.trans (tsum_congr fun n => ?_) (g.tsum_eq.trans (by rw [div_eq_mul_inv, mul_assoc]))
    simp only [G]
    rw [Real.rpow_add_natCast hx.1.ne']
    push_cast
    ring
  rw [e2] at k
  simpa only [e1] using k


end Steklov.Realization.Analytic
