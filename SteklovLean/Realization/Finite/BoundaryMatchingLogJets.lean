module

public import SteklovLean.Realization.Finite.CriticalBackgroundJets
public import SteklovLean.Realization.Finite.PositiveEntropyJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The original boundary physical scale has a nonsingular logarithm at d=0. -/
theorem criticalBoundaryScale_log_continuousAt_zero :
    ContinuousAt (fun d : ℝ => Real.log (2*realizationCriticalParameter d)) 0 := by
  have hp : 0 < realizationCriticalParameter 0 := by
    have hh := realizationCriticalParameter_ge_half (by norm_num : (0 : ℝ) ≤ 1/2)
    linarith
  have hc : ContinuousAt (fun d : ℝ => 2*realizationCriticalParameter d) 0 := by
    unfold realizationCriticalParameter
    fun_prop
  exact hc.log (mul_ne_zero (by norm_num) hp.ne')

/-- Exact genuine weight jets of the original boundary matching logarithm. -/
theorem boundaryMatchingLog_weight_jet_eq (n : ℕ) {c w : ℝ}
    (hc : 0 < c) (hw : 0 < w) (d : ℝ) :
    iteratedDeriv n (fun z : ℝ => d*z*Real.log (2*c/z)) w =
      iteratedDeriv n (fun z : ℝ => z) w * (d*Real.log (2*c)) -
        iteratedDeriv n (fun z : ℝ => d*(z*Real.log z)) w := by
  have he : (fun z : ℝ => d*z*Real.log (2*c/z)) =ᶠ[𝓝 w]
      (fun z : ℝ => z*(d*Real.log (2*c))-d*(z*Real.log z)) := by
    filter_upwards [lt_mem_nhds hw] with z hz
    rw [Real.log_div (mul_ne_zero (by norm_num) hc.ne') hz.ne']
    ring
  rw [(he.iteratedDeriv n).eq_of_nhds]
  have h1 : ContDiffAt ℝ n (fun z : ℝ => z*(d*Real.log (2*c))) w :=
    contDiffAt_id.mul contDiffAt_const
  have h2 : ContDiffAt ℝ n (fun z : ℝ => d*(z*Real.log z)) w := by
    have hh := positiveEntropy_iteratedDeriv_contDiffAt 0 hw
    simp only [iteratedDeriv_zero] at hh
    exact (contDiffAt_const.mul hh).of_le (by simp)
  rw [iteratedDeriv_fun_sub h1 h2,iteratedDeriv_mul_const_field]

/-- Every fixed genuine waist derivative of the boundary correction has
precisely the source rate, uniformly on arbitrary compact positive waists. -/
theorem criticalBoundaryMatchingLog_allOrders_source_rate (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ w ∈ K, 0 < w) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ w ∈ K,
      |iteratedDeriv n (fun z : ℝ => d*z*Real.log
        (2*realizationCriticalParameter d/z)) w| ≤ A*d*Real.log (1/d) := by
  obtain ⟨E,hE,hentropy⟩ := positiveEntropy_scaled_allOrders_source_rate n hK hpos
  obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_abs.continuousOn
  let C := |Real.log (2*realizationCriticalParameter 0)|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hconst : ∀ᶠ d : ℝ in 𝓝[>] 0,
      |Real.log (2*realizationCriticalParameter d)| ≤ C := by
    have ht : Tendsto (fun d : ℝ => |Real.log (2*realizationCriticalParameter d)|)
        (𝓝[>] 0) (𝓝 |Real.log (2*realizationCriticalParameter 0)|) :=
      criticalBoundaryScale_log_continuousAt_zero.abs.tendsto.mono_left nhdsWithin_le_nhds
    exact (ht.eventually_lt_const (show |Real.log (2*realizationCriticalParameter 0)| < C by
      dsimp [C]; linarith)).mono (fun d hd => hd.le)
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  have hB0 : 0 < max B 0+1 := by positivity
  refine ⟨(max B 0+1)*C+E,by positivity,?_⟩
  filter_upwards [hentropy,hconst,hlog,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d he hc hL hdpos hdhalf
  intro w hw
  have hcrit := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  rw [boundaryMatchingLog_weight_jet_eq n hcrit.1 (hpos w hw)]
  have hid : |iteratedDeriv n (fun z : ℝ => z) w| ≤ max B 0+1 := by
    have hb := hB (mem_image_of_mem abs hw)
    have ha := affine_iteratedDeriv_bound n 0 1 w
    simp only [zero_add,one_mul,abs_one] at ha
    exact ha.trans (by linarith [le_max_left B 0])
  have hp : |d*Real.log (2*realizationCriticalParameter d)| ≤ C*d*Real.log (1/d) := by
    rw [abs_mul,abs_of_pos hdpos]
    have hb := mul_le_mul_of_nonneg_left hc hdpos.le
    have hh : 0 ≤ C*d := le_of_lt (mul_pos hC hdpos)
    nlinarith
  have hm := mul_le_mul hid hp (abs_nonneg _) hB0.le
  calc
    _ ≤ |iteratedDeriv n (fun z : ℝ => z) w *
        (d*Real.log (2*realizationCriticalParameter d))| +
        |iteratedDeriv n (fun z : ℝ => d*(z*Real.log z)) w| := abs_sub _ _
    _ ≤ (max B 0+1)*(C*d*Real.log (1/d))+E*d*Real.log (1/d) := by
      rw [abs_mul]
      exact add_le_add hm (he w hw)
    _ = _ := by ring


end SteklovLean.Realization.Finite


