module

public import SteklovLean.Realization.Analytic.Interface.ExactDoublingBridgeWaists
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingCentreOffsets
public import SteklovLean.Realization.Analytic.StackingCutLength

@[expose] public section

/-! The scalar `ε₃` scale in the positive-genus doubling reference inverse.
This proves the source's super-polynomial decay from the exact waist-scale and
positive limiting waist-ratio interfaces. It does not construct the actual
sheet/neck coupling operator or prove its operator-norm estimate. -/

noncomputable section
open Filter Topology

namespace Steklov.Realization.Analytic

open Interface Neck

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem tendsto_article_d_log_inv_d_zero_local :
    Tendsto (fun d : ℝ => d * Real.log (1/d)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun d : ℝ => d * |Real.log d|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) (by norm_num : (0 : ℝ) < 1)
    have heq : (fun d : ℝ => d * Real.log d) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun d : ℝ => Real.log d * d ^ (1 : ℝ)) := by
      filter_upwards with d
      simp only [Real.rpow_one]
      ring
    have h' : Tendsto (fun d : ℝ => d * Real.log d)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.rpow_one] using (tendsto_congr' heq).mpr h
    have habs : (fun d : ℝ => d * |Real.log d|) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun d => -(d * Real.log d)) := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with d hd hd1
      rw [abs_of_nonpos (Real.log_nonpos hd.le hd1.le)]
      ring
    simpa only [neg_zero] using (tendsto_congr' habs).mpr h'.neg
  have heq : (fun d : ℝ => d * Real.log (1/d)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => d * |Real.log d|) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hd1
    have hlogd : Real.log d ≤ 0 := Real.log_nonpos hd.le hd1.le
    rw [one_div, Real.log_inv, abs_of_nonpos hlogd]
  exact (tendsto_congr' heq).mpr hlog


theorem exactDoublingWaistScale_eventually_le_exp_local
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      data.waistScale d ≤ Real.exp (-((data.coupling / 2) * d⁻¹)) := by
  have hscaled : Tendsto (fun d : ℝ => data.C * (d * Real.log (1 / d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_article_d_log_inv_d_zero_local.const_mul data.C
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      data.C * (d * Real.log (1 / d)) < data.coupling / 2 :=
    (tendsto_order.mp hscaled).2 (data.coupling / 2) (half_pos data.coupling_pos)
  filter_upwards [data.waistScale_pos, data.waistScale_log_bound, hsmall,
      self_mem_nhdsWithin] with d hτpos hτbound hsmall hd0
  change 0 < d at hd0
  have hClog : data.C * Real.log (1 / d) < data.coupling / (2 * d) := by
    have hmul := mul_lt_mul_of_pos_right hsmall (one_div_pos.mpr hd0)
    have hleft : data.C * (d * Real.log (1 / d)) * (1 / d) =
        data.C * Real.log (1 / d) := by field_simp [hd0.ne']
    have hright : data.coupling / 2 * (1 / d) = data.coupling / (2 * d) := by
      field_simp [hd0.ne']
    rw [hleft, hright] at hmul
    exact hmul
  have hup := (abs_le.mp hτbound).2
  have hratio : data.coupling / d = 2 * (data.coupling / (2 * d)) := by
    field_simp [hd0.ne']
  rw [hratio] at hup
  have hlog : Real.log (data.waistScale d) < -(data.coupling / (2 * d)) := by
    have hsum := lt_of_le_of_lt hup hClog
    linarith
  have hexponent : -(data.coupling / (2 * d)) = -((data.coupling / 2) * d⁻¹) := by
    field_simp [hd0.ne']
  rw [← Real.exp_log hτpos]
  exact (Real.exp_lt_exp.mpr (hexponent ▸ hlog)).le

/-- The positive logarithmic size `s=|log τ|` of the exact doubling scale. -/
def articleDoublingReferenceLogScale
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) (d : ℝ) : ℝ :=
  -Real.log (data.waistScale d)

/-- The exact physical waist `a_e=τ` times its full/half dimensionless ratio. -/
def articleDoublingReferencePhysicalWaist
    {ι : Type*} (data : ExactDoublingCentreOffsets ι)
    (W : ExactDoublingBridgeWaists E) (d : ℝ) (e : E) : ℝ :=
  data.waistScale d * W.ratio d e

/-- The source cut radius `R=(5/2)√τ` for the exact doubling scale. -/
def articleDoublingReferenceCutRadius
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) (d : ℝ) : ℝ :=
  (5 / 2 : ℝ) * Real.sqrt (data.waistScale d)

/-- Since `s=-log τ`, the source cut radius is exactly `(5/2)e^{-s/2}`. -/
theorem articleDoublingReferenceCutRadius_eq_exp
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) {d : ℝ}
    (hτ : 0 < data.waistScale d) :
    articleDoublingReferenceCutRadius data d =
      (5 / 2 : ℝ) * Real.exp (-articleDoublingReferenceLogScale data d / 2) := by
  unfold articleDoublingReferenceCutRadius articleDoublingReferenceLogScale
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hτ]
  congr 1
  ring

/-- The source catenoid cut length `arcosh(R/a_e)`, with `R=(5/2)√τ`. -/
def articleDoublingReferenceNeckLength
    {ι : Type*} (data : ExactDoublingCentreOffsets ι)
    (W : ExactDoublingBridgeWaists E) (d : ℝ) (e : E) : ℝ :=
  stackingCutLength (articleDoublingReferenceLogScale data d) (W.ratio d e)

/-- The logarithmic neck-length expression is exactly the article's
`arcosh(R/a_e)` with `R=(5/2)√τ` and `a_e=τω_e` or `τκ_j`. -/
theorem articleDoublingReferenceNeckLength_eq_source
    {ι : Type*} (data : ExactDoublingCentreOffsets ι)
    (W : ExactDoublingBridgeWaists E) {d : ℝ} (e : E)
    (hτ : 0 < data.waistScale d) :
    articleDoublingReferenceNeckLength data W d e =
      Real.arcosh (articleDoublingReferenceCutRadius data d /
        articleDoublingReferencePhysicalWaist data W d e) := by
  have hexp : Real.exp (-articleDoublingReferenceLogScale data d) =
      data.waistScale d := by
    dsimp [articleDoublingReferenceLogScale]
    rw [neg_neg, Real.exp_log hτ]
  rw [articleDoublingReferenceNeckLength, stackingCutLength_eq_geometric_scale,
    hexp]
  unfold articleDoublingReferenceCutRadius articleDoublingReferencePhysicalWaist
  congr 1
  congr 1
  ring


/-- The exact doubling logarithmic scale diverges as `d→0+`. -/
theorem articleDoublingReferenceLogScale_tendsto_atTop
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) :
    Tendsto (articleDoublingReferenceLogScale data) (𝓝[>] (0 : ℝ)) atTop := by
  have hbase : Tendsto (fun d : ℝ => (data.coupling / 2) * d⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos data.coupling_pos)
  have hle : (fun d : ℝ => (data.coupling / 2) * d⁻¹) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (articleDoublingReferenceLogScale data) := by
    filter_upwards [exactDoublingWaistScale_eventually_le_exp_local data,
      data.waistScale_pos] with d hτ hτpos
    have hlog := Real.log_le_log hτpos hτ
    rw [Real.log_exp] at hlog
    change (data.coupling / 2) * d⁻¹ ≤ -Real.log (data.waistScale d)
    nlinarith
  exact tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hle hbase


end Steklov.Realization.Analytic
