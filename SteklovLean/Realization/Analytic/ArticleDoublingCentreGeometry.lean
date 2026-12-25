module

public import SteklovLean.Realization.Analytic.HoleResidualCorrectionSmallRadius
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingCentreOffsets

@[expose] public section

/-! The exact-doubling centre-rate interface implies local centre geometry. -/

open Filter Topology

namespace Steklov.Realization.Analytic

/-- The article's cut radius `R=(5/2)√τ` for the zero-force doubling data. -/
noncomputable def articleDoublingCutRadius
    {ι : Type*}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets ι)
    (d : ℝ) : ℝ :=
  (5/2) * Real.sqrt (data.waistScale d)

/-- The small parameter in the article's zero-force centre estimate obeys
`d log(1/d) → 0` on the positive side. -/
theorem tendsto_article_d_log_inv_d_zero :
    Tendsto (fun d : ℝ => d * Real.log (1/d)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun d : ℝ => d * |Real.log d|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [pow_one] using tendsto_radius_abs_log_pow_zero 1
  have heq : (fun d : ℝ => d * Real.log (1/d)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d : ℝ => d * |Real.log d|) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hd1
    have hlogd : Real.log d ≤ 0 := Real.log_nonpos hd.le hd1.le
    rw [one_div, Real.log_inv, abs_of_nonpos hlogd]
  exact (tendsto_congr' heq).mpr hlog


/-- The exact zero-force waist asymptotic supplies the conversion used in the
article's polynomial bookkeeping: eventually `d⁻¹` is bounded by a constant
times `|log τ|`, with `τ` the actual waist scale from the same data. -/
theorem exact_doubling_inverse_parameter_le_log_waist
    {ι : Type*}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets ι) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      1/d ≤ (2/data.coupling) * |Real.log (data.waistScale d)| := by
  have hscaled : Tendsto (fun d : ℝ => data.C * (d * Real.log (1/d)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_article_d_log_inv_d_zero.const_mul data.C
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      data.C * (d * Real.log (1/d)) < data.coupling/2 :=
    (tendsto_order.mp hscaled).2 (data.coupling/2)
      (half_pos data.coupling_pos)
  have hdpos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  filter_upwards [data.waistScale_log_bound, hsmall, hdpos]
    with d hwaist hsmall hdpos
  have htriangle : data.coupling/d ≤
      |Real.log (data.waistScale d)| +
        |Real.log (data.waistScale d) + data.coupling/d| := by
    have hdecomp : data.coupling/d =
        -Real.log (data.waistScale d) +
          (Real.log (data.waistScale d) + data.coupling/d) := by ring
    calc
      data.coupling/d = |data.coupling/d| :=
        (abs_of_pos (div_pos data.coupling_pos hdpos)).symm
      _ = |-Real.log (data.waistScale d) +
          (Real.log (data.waistScale d) + data.coupling/d)| := congrArg abs hdecomp
      _ ≤ |-Real.log (data.waistScale d)| +
          |Real.log (data.waistScale d) + data.coupling/d| := abs_add_le _ _
      _ = |Real.log (data.waistScale d)| +
          |Real.log (data.waistScale d) + data.coupling/d| := by rw [abs_neg]
  have hbound : |Real.log (data.waistScale d) + data.coupling/d| ≤
      data.C * Real.log (1/d) := hwaist
  have htriangle' : data.coupling/d ≤
      |Real.log (data.waistScale d)| + data.C * Real.log (1/d) :=
    htriangle.trans (by linarith [hbound])
  have hscaled' : data.coupling ≤
      d * |Real.log (data.waistScale d)| +
        data.C * (d * Real.log (1/d)) := by
    have hmul := mul_le_mul_of_nonneg_left htriangle' hdpos.le
    have hcancel : d * (data.coupling/d) = data.coupling :=
      mul_div_cancel₀ data.coupling hdpos.ne'
    calc
      data.coupling = d * (data.coupling/d) := hcancel.symm
      _ ≤ d * (|Real.log (data.waistScale d)| + data.C * Real.log (1/d)) := hmul
      _ = d * |Real.log (data.waistScale d)| +
          data.C * (d * Real.log (1/d)) := by ring
  have hlog_lower : data.coupling/2 ≤
      d * |Real.log (data.waistScale d)| := by
    linarith
  apply (div_le_iff₀ hdpos).2
  calc
    1 = (2/data.coupling) * (data.coupling/2) := by
      field_simp [data.coupling_pos.ne']
    _ ≤ (2/data.coupling) *
        (d * |Real.log (data.waistScale d)|) :=
      mul_le_mul_of_nonneg_left hlog_lower
        (div_nonneg (by norm_num) data.coupling_pos.le)
    _ = ((2/data.coupling) * |Real.log (data.waistScale d)|) * d := by ring


/-- The same zero-force estimate keeps every exact full-centre shift in the
two-sided unit neighbourhood, uniformly over its finite index. -/
theorem exact_doubling_centres_eventually_unit_bounded
    {ι : Type*}
    (data : Steklov.Realization.Analytic.Interface.ExactDoublingCentreOffsets ι) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i, |data.shift d i| ≤ 1 := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      data.C * (d * Real.log (1/d)) < 1 :=
    (tendsto_order.mp (tendsto_article_d_log_inv_d_zero.const_mul data.C)).2 1
      (by norm_num)
  filter_upwards [data.shift_bound, hsmall] with d hbound hsmall i
  exact (hbound i).trans (le_of_lt hsmall)


end Steklov.Realization.Analytic
