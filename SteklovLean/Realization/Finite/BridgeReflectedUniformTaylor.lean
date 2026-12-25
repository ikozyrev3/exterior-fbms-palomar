module

public import SteklovLean.Realization.Finite.InteriorInteractionJointJets
public import SteklovLean.Realization.Finite.VariableShiftBounds

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Fixing the source height does not increase the full iterated derivative
norm of a smooth joint two-height and angle function. -/
theorem twoHeightFixedSource_iteratedFDeriv_norm_le
    {f : (ℝ × ℝ) × ℝ → ℝ} (xp : ℝ) (v : ℝ × ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f ((v.1,xp),v.2)) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ × ℝ => f ((y.1,xp),y.2)) v‖ ≤
      ‖iteratedFDeriv ℝ n f ((v.1,xp),v.2)‖ := by
  let L : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let a : (ℝ × ℝ) × ℝ := ((0,xp),0)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    have h1 := norm_fst_le y
    have h2 := norm_snd_le y
    simpa [L, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using And.intro h1 h2
  have hf' : ContDiffAt ℝ ∞ f (a+L v) := by simpa [a,L] using hf
  have hh := affineLinearPullback_iteratedFDeriv_norm_bound_at L a n v hf'
  have hp : ‖L‖^n ≤ 1 := by
    exact pow_le_one₀ (norm_nonneg _) hL
  have hn : 0 ≤ ‖iteratedFDeriv ℝ n f (a+L v)‖ := norm_nonneg _
  have hbound := mul_le_of_le_one_right hn hp
  have hresult := hh.trans hbound
  simpa [a,L] using hresult

/-- Uniform critical d^40 Hessian control for the actual reflected series
with fixed source offset, on all target offsets in a bounded strip. -/
theorem greenReflectedSeries_fixed_source_critical_hessian_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x xp θ : ℝ, |x| ≤ M → |xp| ≤ M →
        ‖iteratedFDeriv ℝ 2 (fun y : ℝ × ℝ =>
          greenReflectedSeries (realizationCriticalParameter d) (realizationCriticalHeight d+xp)
            (realizationCriticalHeight d+y.1,y.2)) (x,θ)‖ ≤ C*d^40 := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedJetSeries_joint_allOrders_critical_bound 2 0 0 0 hM
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hg hd hdhalf x xp θ hx hxp
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    greenReflectedSeries (realizationCriticalParameter d) (realizationCriticalHeight d+q.1.2)
      (realizationCriticalHeight d+q.1.1,q.2)
  have hraw := greenReflectedSeries_joint_contDiffAt hc.1 hc.2
    ((realizationCriticalHeight d+x,realizationCriticalHeight d+xp),θ) (hg x hx).1 (hg xp hxp).1
  have hF : ContDiffAt ℝ ∞ F ((x,xp),θ) := by
    have hm : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
        ((realizationCriticalHeight d+q.1.1,realizationCriticalHeight d+q.1.2),q.2)) ((x,xp),θ) := by fun_prop
    exact hraw.comp ((x,xp),θ) hm
  have hslice := twoHeightFixedSource_iteratedFDeriv_norm_le xp (x,θ) 2 hF
  have hjoint := hb x xp θ hx hxp
  simp only [greenReflectedMixedJetSeries_zero] at hjoint
  exact hslice.trans hjoint

/-- Uniform d^40 quadratic Taylor control of the actual reflected series,
including the source and all angles, for bounded height offsets. -/
theorem greenReflectedSeries_critical_uniform_taylor (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x xp θ : ℝ, |x| ≤ M → |xp| ≤ M →
      let f := fun y : ℝ × ℝ => greenReflectedSeries (realizationCriticalParameter d)
        (realizationCriticalHeight d+xp) (realizationCriticalHeight d+y.1,y.2)
      |f (x,θ)-f (xp,0)-fderiv ℝ f (xp,0) (x-xp,θ)| ≤
        C*d^40*‖((x-xp,θ) : ℝ × ℝ)‖^2 := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedSeries_fixed_source_critical_hessian_bound M hM
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hg hd hdhalf x xp θ hx hxp f
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  let D : Set (ℝ × ℝ) := Icc (-M) M ×ˢ univ
  have hD : Convex ℝ D := (convex_Icc _ _).prod convex_univ
  have hbase : (xp,0) ∈ D := ⟨abs_le.mp hxp, mem_univ _⟩
  have hend : (x,θ) ∈ D := ⟨abs_le.mp hx, mem_univ _⟩
  have hf (p : ℝ × ℝ) (hp : p ∈ D) : ContDiffAt ℝ 2 f p := by
    rcases p with ⟨u,v⟩
    have hu : |u| ≤ M := abs_le.mpr hp.1
    have hraw := greenReflectedSeries_joint_contDiffAt hc.1 hc.2
      ((realizationCriticalHeight d+u,realizationCriticalHeight d+xp),v) (hg u hu).1 (hg xp hxp).1
    have hm : ContDiffAt ℝ 2 (fun y : ℝ × ℝ =>
      ((realizationCriticalHeight d+y.1,realizationCriticalHeight d+xp),y.2)) (u,v) := by fun_prop
    exact (hraw.of_le (by simp)).comp (u,v) hm
  have hb' (p : ℝ × ℝ) (hp : p ∈ D) :
      ‖fderiv ℝ (fun q => fderiv ℝ f q) p‖ ≤ C*d^40 := by
    have heq : ‖fderiv ℝ (fun q => fderiv ℝ f q) p‖ = ‖iteratedFDeriv ℝ 2 f p‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [heq]
    rcases p with ⟨u,v⟩
    exact hb u xp v (abs_le.mpr hp.1) hxp
  have hl (p : ℝ × ℝ) (hp : p ∈ D) (q : ℝ × ℝ) (hq : q ∈ D) :
      ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ C*d^40*‖p-q‖ :=
    hD.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hf z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) hb' hq hp
  have hrem := convex_taylor_remainder_bound hD f
    (fun z hz => (hf z hz).differentiableAt (by norm_num)) (by positivity : 0 ≤ C*d^40) hl hbase hend
  have hsub : ((x,θ) : ℝ × ℝ) - (xp,0) = (x-xp,θ) := by ext <;> simp
  rw [hsub] at hrem
  simpa [Real.norm_eq_abs] using hrem

end SteklovLean.Realization.Finite


