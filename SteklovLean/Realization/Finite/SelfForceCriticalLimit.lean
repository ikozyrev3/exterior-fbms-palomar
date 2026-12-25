module

public import SteklovLean.Realization.Finite.SelfForceFarHeight

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Asymptotics
namespace SteklovLean.Realization.Finite

/-- The ORIGINAL base height artanh(c(d)) is continuous through the
critical parameter; the denominator and logarithm argument are proved nonzero. -/
theorem realizationCriticalParameter_artanh_continuousAt_zero :
    ContinuousAt (fun d : ℝ => Real.artanh (realizationCriticalParameter d)) 0 := by
  have hc : Continuous realizationCriticalParameter := by unfold realizationCriticalParameter; fun_prop
  have hpos : 0 < realizationCriticalParameter 0 := by
    have hh := realizationCriticalParameter_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hs : realizationCriticalParameter 0 ^ 2 = (1 / 2 : ℝ) := by
    unfold realizationCriticalParameter
    norm_num [Real.sq_sqrt]
  have hc1 : realizationCriticalParameter 0 < 1 := by nlinarith
  have hq : ContinuousAt (fun d : ℝ => (1 + realizationCriticalParameter d) /
      (1 - realizationCriticalParameter d)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · linarith
  have hqpos : 0 < (1 + realizationCriticalParameter 0) / (1 - realizationCriticalParameter 0) :=
    div_pos (by linarith) (by linarith)
  unfold Real.artanh
  exact hq.sqrt.log (Real.sqrt_pos.mpr hqpos).ne'

/-- The actual source error scale tends to zero on its EXACT critical
approach, including the logarithmic growth of the source T(d). -/
theorem realizationCriticalHeight_weighted_tendsto_zero :
    Tendsto (fun d : ℝ => (1 + realizationCriticalHeight d) * d ^ (20 : ℕ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_id
  have hd : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := hid.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun d : ℝ => d ^ (20 : ℕ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hd.pow 20
  have ht0 : Tendsto (fun d : ℝ => Real.artanh (realizationCriticalParameter d))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.artanh (realizationCriticalParameter 0))) :=
    realizationCriticalParameter_artanh_continuousAt_zero.tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun d : ℝ => Real.log d * d ^ (20 : ℕ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := (20 : ℕ)) (by norm_num)
  have hpart := (ht0.const_add 1).mul hpow
  have hh : Tendsto (fun d : ℝ => (1 + Real.artanh (realizationCriticalParameter d)) * d ^ (20 : ℕ) -
      10 * (Real.log d * d ^ (20 : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using hpart.sub (hlog.const_mul 10)
  convert hh using 1
  funext d
  unfold realizationCriticalHeight
  rw [one_div, Real.log_inv]
  ring


end SteklovLean.Realization.Finite


