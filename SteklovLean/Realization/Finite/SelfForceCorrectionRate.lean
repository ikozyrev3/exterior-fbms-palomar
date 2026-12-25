module

public import SteklovLean.Realization.Finite.CriticalPhysicalLogRadius
public import SteklovLean.Realization.Finite.KernelLimit
public import SteklovLean.Realization.Finite.SelfForceSmoothCriticalLimit

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The exact critical weighted error factor obeys the source scale.
The original artanh base height is bounded, not discarded. -/
theorem realizationCriticalHeight_weighted_source_rate :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      (1+realizationCriticalHeight d)*d^(20 : ℕ) ≤ A*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := criticalPhysicalLogConstants_eventually_bound
  refine ⟨C+11,by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [hbound,hlog,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hb hL hdpos hd1
  have hd : 0 < d := hdpos
  have ht : Real.artanh (realizationCriticalParameter d) ≤ C := by
    linarith [le_abs_self (Real.artanh (realizationCriticalParameter d)),
      abs_nonneg (Real.log (2*neckScale (realizationCriticalParameter d)))]
  have hp : d^(20 : ℕ) ≤ d := by
    calc
      d^20 = d*d^19 := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1.le) hd.le
      _ = d := mul_one d
  have hnonneg : 0 ≤ 1+C+10*Real.log (1/d) := by positivity
  have hh : (1+realizationCriticalHeight d)*d^20 ≤ (1+C+10*Real.log (1/d))*d := by
    have hheight : 1+realizationCriticalHeight d ≤ 1+C+10*Real.log (1/d) := by
      unfold realizationCriticalHeight
      linarith
    exact (mul_le_mul_of_nonneg_right hheight (pow_nonneg hd.le 20)).trans
      (mul_le_mul_of_nonneg_left hp hnonneg)
  have hc : 1+C ≤ (C+1)*Real.log (1/d) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc hd.le]

/-- Exact all-orders jets of the ORIGINAL own radial force WITH its
original -w/2 correction, on the genuine smooth far tail. -/
theorem interiorPoleRadialSelfForce_corrected_iteratedDeriv (m : ℕ) {c s : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (hs : Real.artanh c+1 < s) :
    iteratedDeriv m (fun t => interiorPoleRadialSelfForce c t-radialW t/2) s =
      (iteratedDeriv (m+1) (selfForceR1 c) s+
        iteratedDeriv m (fun t => 1-radialW t) s)/2 := by
  have hcpos : 0 < c := by linarith
  have he : (fun t => interiorPoleRadialSelfForce c t-radialW t/2) =ᶠ[𝓝 s]
      (fun t => (1/2 : ℝ)*deriv (selfForceR1 c) t+(1/2 : ℝ)*(1-radialW t)) := by
    filter_upwards [Ioi_mem_nhds (show Real.artanh c < s by linarith)] with t ht
    rw [interiorPoleRadialSelfForce_eq hcpos hc1 hd ht]
    ring
  have hR : ContDiffAt ℝ ∞ (selfForceR1 c) s :=
    (selfForceR1_contDiffOn_far hcpos hc1).contDiffAt (isOpen_Ioi.mem_nhds hs)
  have hD : ContDiffAt ℝ ∞ (deriv (selfForceR1 c)) s := hR.derivWithin (m := ∞) (by simp)
  have hW : ContDiffAt ℝ ∞ (fun t : ℝ => 1-radialW t) s :=
    contDiffAt_const.sub radialW_contDiff.contDiffAt
  rw [(he.iteratedDeriv m).eq_of_nhds,
    iteratedDeriv_fun_add ((contDiffAt_const.mul hD).of_le (by simp))
      ((contDiffAt_const.mul hW).of_le (by simp)),iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,← iteratedDeriv_succ']
  ring

/-- EVERY actual offset derivative of the original corrected own radial
force has the precise source rate, uniformly on any compact offset set. -/
theorem criticalSelfForceCorrection_allOrders_source_rate (m : ℕ)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      |iteratedDeriv m (fun u : ℝ =>
        interiorPoleRadialSelfForce (realizationCriticalParameter d) (realizationCriticalHeight d+u)-
          radialW (realizationCriticalHeight d+u)/2) x| ≤ C*d*Real.log (1/d) := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨R,hR,hrbound⟩ := selfForceR1_critical_offset_compact_bound (m+1) hK
  obtain ⟨A,hA,hscale⟩ := realizationCriticalHeight_weighted_source_rate
  obtain ⟨B,hB,hW⟩ := one_sub_radialW_critical_allOrders_bound m
  let E := B*Real.exp (2*max M 0)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨R*A+E,by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [hrbound,hscale,hlog,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hr hs hL hdpos hdhalf
  intro x hx
  have hd : 0 < d := hdpos
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact hd.ne'
  have hxb : |x| ≤ max M 0 := (hM (mem_image_of_mem abs hx)).trans (le_max_left _ _)
  have hw := hW d (max M 0) x hd hxb
  obtain ⟨hfar,hrr⟩ := hr x hx
  have htR := congrFun (iteratedDeriv_comp_const_add (m+1)
    (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d)) x
  rw [htR] at hrr
  have htW := congrFun (iteratedDeriv_comp_const_add m
    (fun t : ℝ => 1-radialW t) (realizationCriticalHeight d)) x
  rw [htW] at hw
  have hpow : d^(20 : ℕ) ≤ d := by
    calc
      d^20 = d*d^19 := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le (by linarith : d ≤ 1)) hd.le
      _ = d := mul_one d
  have hrr' : |iteratedDeriv (m+1) (selfForceR1 (realizationCriticalParameter d))
      (realizationCriticalHeight d+x)| ≤ R*A*d*Real.log (1/d) := by
    have hh := mul_le_mul_of_nonneg_left hs hR.le
    have he : R*(1+realizationCriticalHeight d)*d^20 ≤ R*A*d*Real.log (1/d) := by nlinarith [hh]
    exact hrr.trans he
  have hw' : |iteratedDeriv m (fun t : ℝ => 1-radialW t) (realizationCriticalHeight d+x)| ≤ E*d*Real.log (1/d) := by
    have hh := mul_le_mul_of_nonneg_left hpow hE.le
    have hEd : 0 ≤ E*d := by positivity
    exact hw.trans (by change E*d^20 ≤ _; nlinarith)
  rw [congrFun (iteratedDeriv_comp_const_add m
      (fun t : ℝ => interiorPoleRadialSelfForce (realizationCriticalParameter d) t-radialW t/2)
      (realizationCriticalHeight d)) x,
    interiorPoleRadialSelfForce_corrected_iteratedDeriv m (realizationCriticalParameter_ge_half hdhalf.le)
      hc.2 hcrit hfar,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha := abs_add_le
    (iteratedDeriv (m+1) (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d+x))
    (iteratedDeriv m (fun t : ℝ => 1-radialW t) (realizationCriticalHeight d+x))
  have hnonneg : 0 ≤ (R*A+E)*d*Real.log (1/d) := by positivity
  nlinarith


end SteklovLean.Realization.Finite


