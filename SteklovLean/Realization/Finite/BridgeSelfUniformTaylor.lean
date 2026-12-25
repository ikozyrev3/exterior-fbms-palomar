module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.BridgeReflectedUniformTaylor

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The actual reflected series has a uniform critical-scale quadratic
Taylor estimate in the absolute cylinder coordinates. -/
theorem reflected_absolute_critical_uniform_taylor (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x xp θ : ℝ, |x| ≤ M → |xp| ≤ M →
      let s := realizationCriticalHeight d+xp
      let t := realizationCriticalHeight d+x
      let f := greenReflectedSeries (realizationCriticalParameter d) s
      |f (t,θ)-f (s,0)-fderiv ℝ f (s,0) (t-s,θ)| ≤
        C*d^40*‖((t-s,θ) : ℝ × ℝ)‖^2 := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedSeries_critical_uniform_taylor M hM
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hg hd hdhalf x xp θ hx hxp s t f
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  have hraw := greenReflectedSeries_joint_contDiffAt hc.1 hc.2 ((s,s),0) (by simpa [s] using (hg xp hxp).1) (by simpa [s] using (hg xp hxp).1)
  have hf : DifferentiableAt ℝ f (s,0) := by
    have hm : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => ((y.1,s),y.2)) (s,0) := by fun_prop
    exact ((hraw.of_le (by simp)).comp (s,0) hm).differentiableAt (by norm_num)
  let a : ℝ × ℝ := (realizationCriticalHeight d,0)
  have hp : (xp,0)+a = (s,0) := by ext <;> simp [a,s] <;> ring
  have hmap := (hasFDerivAt_id (𝕜 := ℝ) ((xp,0) : ℝ × ℝ)).add_const a
  have hderiv : fderiv ℝ (fun y : ℝ × ℝ => f (y+a)) (xp,0) = fderiv ℝ f (s,0) := by
    have hf' : DifferentiableAt ℝ f (((xp,0) : ℝ × ℝ)+a) := by rw [hp]; exact hf
    have hh := hf'.hasFDerivAt.comp ((xp,0) : ℝ × ℝ) hmap
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id,hp] using hh.fderiv
  have hh := hb x xp θ hx hxp
  have hfun : (fun y : ℝ × ℝ => greenReflectedSeries (realizationCriticalParameter d)
      (realizationCriticalHeight d+xp) (realizationCriticalHeight d+y.1,y.2)) =
      (fun y : ℝ × ℝ => f (y+a)) := by
    funext y
    rcases y with ⟨u,v⟩
    simp [f,s,a,Prod.mk_add_mk,add_comm]
  rw [hfun] at hh
  dsimp only at hh
  rw [hderiv] at hh
  simpa [a,s,t,Prod.mk_add_mk,add_comm] using hh

end SteklovLean.Realization.Finite.BridgeScale


