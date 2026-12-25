module

public import SteklovLean.Realization.Finite.BridgeSelfUniformAssembled

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The actual weighted interior self-pole regular part has a uniform
critical-scale quadratic-logarithmic Taylor bound with the neck factor. -/
theorem weighted_interior_regular_critical_uniform_taylor (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x xp θ R τ w : ℝ,
      |x| ≤ M → |xp| ≤ M → |x-xp| ≤ R → |θ| ≤ R → R ≤ 1 → 0 ≤ τ → 0 ≤ w →
      let c := realizationCriticalParameter d
      let s := realizationCriticalHeight d+xp
      let t := realizationCriticalHeight d+x
      let f := fun y : ℝ × ℝ => τ*w*interiorPoleRegularPartLift c s y
      |f (t,θ)-f (s,0)-fderiv ℝ f (s,0) (t-s,θ)| ≤
        C*(τ*w)*R^2*(2+Real.log (2/R)) := by
  obtain ⟨C,hC,hbound⟩ := interior_regular_critical_uniform_taylor M hM
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hg hd hdhalf x xp θ R τ w hx hxp hr ha hR hτ hw c s t f
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    dsimp [c]
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact hd.ne'
  have hs : Real.artanh c < s := by
    have hh := (hg xp hxp).1
    dsimp [c,s]
    linarith
  have hdiff : DifferentiableAt ℝ (interiorPoleRegularPartLift c s) (s,0) :=
    (interiorPoleRegularPartLift_contDiffAt_one hc.1 hc.2 hcrit hs).differentiableAt (by norm_num)
  have hfac : 0 ≤ τ*w := mul_nonneg hτ hw
  have he : f (t,θ)-f (s,0)-fderiv ℝ f (s,0) (t-s,θ) =
      (τ*w)*(interiorPoleRegularPartLift c s (t,θ)-interiorPoleRegularPartLift c s (s,0)-
        fderiv ℝ (interiorPoleRegularPartLift c s) (s,0) (t-s,θ)) := by
    dsimp [f]
    rw [fderiv_const_mul hdiff (τ*w),smul_apply]
    ring
  rw [he,abs_mul,abs_of_nonneg hfac]
  have hh := hb x xp θ R hx hxp hr ha hR
  calc
    _ ≤ (τ*w)*(C*R^2*(2+Real.log (2/R))) := mul_le_mul_of_nonneg_left hh hfac
    _ = _ := by ring

end SteklovLean.Realization.Finite.BridgeScale


