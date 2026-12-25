module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness
public import SteklovLean.Realization.Finite.BoundaryRadialReciprocalHessian
public import SteklovLean.Realization.Finite.SelfForceCriticalLimit
public import SteklovLean.Realization.Finite.VerticalGapParametric

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- A C⁶ extension of the actual base height across the edge.
On the physical half disk it agrees with every small horizontal inverse.
The bound on its area defect is independent of d and the centre angle. -/
theorem criticalBranch_area_halfAnnulus {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t A : ℝ, 0 < t ∧ 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∃ B : ℂ → ℝ, B 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
        (∀ z : ℂ, ‖z‖ < t → ContDiffAt ℝ 6 B z ∧
          ∀ θ : Real.Angle, ∀ w : ℝ × ℝ, ‖w‖ ≤ 4*‖(z.re,z.im)‖ →
            nativeBoundaryHorizontal c θ.toReal w = (z.re,z.im) →
            B z = nativeBoundaryChartHeight c θ.toReal w) ∧
        ∀ r : ℝ, 0 < r → r < t →
          let S := complexHalfAnnulus r (2*r)
          let Q := fun z => heightGraphAreaDensity B z-1
          MemScaledHolder S 4 α r Q ∧ scaledHolderNorm S 4 α r Q ≤ A*r^2 := by
  obtain ⟨g,ε,_,hε,_,hg0,hm,hd,hg⟩ := articleCriticalAnnulus_inverse_graph_local_jets 5
  let c₀ := realizationCriticalParameter 0
  let p := ((c₀,0) : ℝ × ℝ)
  let Y := articleAnnulusParametricInverseGraphHeight g
  let J := fun x : (ℝ × ℝ) × ℂ => (x.1,Complex.equivRealProdCLM x.2)
  let H := Y ∘ J
  have hJ : ContDiff ℝ 6 J := by unfold J; fun_prop
  have hH : ContDiffAt ℝ 6 H (p,0) :=
    (hg _ (show J (p,0) ∈ Metric.ball (p,(0:ℝ × ℝ)) ε by
      simpa [J] using (Metric.mem_ball_self (x := (p,(0:ℝ × ℝ))) hε))).2.2.1.comp _ hJ.contDiffAt
  have hz : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun z => H (q,z)) 0 = 0 := by
    filter_upwards [hd,Metric.ball_mem_nhds p hε] with q hq hqe
    have hmem : (q,(0:ℝ × ℝ)) ∈ Metric.ball (p,(0:ℝ × ℝ)) ε := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]; exact ⟨hqe,hε⟩
    have hcd : ContDiffAt ℝ 6 (fun w => Y (q,w)) 0 :=
      (hg _ hmem).2.2.1.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    have h := hcd.differentiableAt (by norm_num)
    have hh := (h.hasFDerivAt.comp (0:ℂ) Complex.equivRealProdCLM.hasFDerivAt).fderiv
    rw [show fderiv ℝ (fun w => Y (q,w)) 0 = 0 from hq] at hh
    exact hh.trans (by simp)
  obtain ⟨s,A,hs,hA,harea⟩ := joint_area_halfAnnulus hH hz hα hα1
  obtain ⟨η,hη,hinj⟩ := criticalBranch_native_horizontal_uniform_injective
  let L := fun x : ℝ × ℂ => ((realizationCriticalParameter x.1,(0:ℝ)),Complex.equivRealProdCLM x.2)
  let U := fun x : ℝ × ℂ => g (L x) - (Real.artanh (realizationCriticalParameter x.1),0)
  have hc : Continuous realizationCriticalParameter := by unfold realizationCriticalParameter; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  have hL0 : L 0 = (p,0) := by simp [L,p,c₀]
  have hgc : ContinuousAt g (L 0) := by
    rw [hL0]; exact (hg _ (Metric.mem_ball_self hε)).2.1.continuousAt
  have hrad : ContinuousAt (fun x : ℝ × ℂ => Real.artanh (realizationCriticalParameter x.1)) 0 := by
    apply ContinuousAt.comp (f := Prod.fst) (g := fun d => Real.artanh (realizationCriticalParameter d))
    · exact realizationCriticalParameter_artanh_continuousAt_zero
    · exact continuous_fst.continuousAt
  have hU : ContinuousAt U 0 := (hgc.comp hL.continuousAt).sub
    (hrad.prodMk continuousAt_const)
  have hU0 : U 0 = 0 := by unfold U; rw [hL0]; exact sub_eq_zero.mpr hg0
  have hlocal : ∀ᶠ x in 𝓝 (0:ℝ × ℂ),
      L x ∈ Metric.ball (p,(0:ℝ × ℝ)) ε ∧ U x ∈ Metric.ball 0 η :=
    (hL.continuousAt.eventually (by rw [hL0]; exact Metric.ball_mem_nhds _ hε)).and
      (hU.eventually (by rw [hU0]; exact Metric.ball_mem_nhds _ hη))
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp hlocal
  have hp : Tendsto (fun d => (realizationCriticalParameter d,(0:ℝ))) (𝓝[>] 0) (𝓝 p) :=
    (hc.continuousAt.prodMk_nhds continuousAt_const).mono_left nhdsWithin_le_nhds
  refine ⟨min s (min b (η/4)),A,by positivity,hA,?_⟩
  filter_upwards [hp.eventually harea,hp.eventually hz,hp.eventually hm,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with d ha hder hmatch hd0 hd1 hdb
  intro c
  have hdpos : 0 < d := hd0
  have hc1 := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hdpos,by linarith⟩)
  refine ⟨fun z => H ((c,0),z),?_,hder,?_,fun r hr hrt => ha r hr (lt_min_iff.mp hrt).1⟩
  · change (articleAnnulusVerticalParam c 0 (g ((c,0),Complex.equivRealProdCLM 0))).2 = 0
    rw [map_zero,show g ((c,0),0) = (Real.artanh c,0) from hmatch]
    simpa [nativeBoundaryChartHeight] using (nativeBoundaryChartHeight_zero_first_jet hc1.1 hc1.2 0).2.1
  intro z hz'
  obtain ⟨hzb,hzη⟩ := lt_min_iff.mp (lt_min_iff.mp hz').2
  have hmz : (d,z) ∈ Metric.ball (0:ℝ × ℂ) b := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_pos hdpos]
    exact ⟨hdb,hzb⟩
  obtain ⟨hl,hu⟩ := hball hmz
  obtain ⟨hproj,_,hcd,_⟩ := hg _ hl
  have hslice : ContDiffAt ℝ 6 (fun w => J ((c,0),w)) z := hJ.contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hcd.comp z hslice,?_⟩
  intro θ w hw hw'
  have hn : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
    simpa [Prod.norm_def,Real.norm_eq_abs] using max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  have hwη : w ∈ Metric.ball 0 η := by rw [mem_ball,dist_zero_right]; linarith
  have he : (Real.artanh c+(U (d,z)).1,θ.toReal+(U (d,z)).2) =
      ((g (L (d,z))).1,(g (L (d,z))).2+θ.toReal) := by
    simp [U,c,add_comm]
  have hi : nativeBoundaryHorizontal c θ.toReal (U (d,z)) = (z.re,z.im) := by
    rw [nativeBoundaryHorizontal,he,articleHorizontalProjection,articleAnnulusVerticalParam_azimuth_shift]
    exact hproj
  have hwu := hinj d hdpos hd1.le θ hu hwη (hi.trans hw'.symm)
  rw [← hwu,nativeBoundaryChartHeight,he,articleAnnulusVerticalParam_azimuth_shift]
  rfl

end SteklovLean.Realization.Finite
