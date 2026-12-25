module

public import SteklovLean.Realization.Finite.BoundaryChordHorizontalHolder
public import SteklovLean.Realization.Finite.BoundaryCriticalUniformChart
public import SteklovLean.Realization.Finite.BridgeHeightJets

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The literal sphere-chart logarithmic denominator together with its
normal linear correction, expressed in the joint absolute coordinates. -/
def criticalBoundaryJointDenomLog (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.log (sphereChartDenom (articleActualAnnulusChart z.1.1 z.1.2 0 z.2.1 z.2.2)) + z.1.1*z.2.1

/-- The actual joint denominator germ is smooth at each marked centre. -/
theorem criticalBoundaryJointDenomLog_contDiffAt {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ criticalBoundaryJointDenomLog ((c,θ),(Real.artanh c,θ)) := by
  have hchart := (articleActualAnnulusChart_factor_joint_contDiffAt (c := c) (θ := θ)
    (p := 0) hc hc1 rfl rfl).2
  let T : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × (ℝ × ℝ))) :=
    fun z => (z.1,(0,z.2))
  have hT : ContDiffAt ℝ ∞ T ((c,θ),(Real.artanh c,θ)) := by dsimp [T]; fun_prop
  have hden := hchart.comp ((c,θ),(Real.artanh c,θ)) hT
  have hbase : sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c) θ) = 1 := by
    simp [articleActualAnnulusChart_center hc hc1,sphereChartDenom]
  have hden' : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      sphereChartDenom (articleActualAnnulusChart z.1.1 z.1.2 0 z.2.1 z.2.2))
      ((c,θ),(Real.artanh c,θ)) := by simpa [T,Function.comp_def] using hden
  have hlog := hden'.log (by simp [hbase])
  have hlinear : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1*z.2.1)
      ((c,θ),(Real.artanh c,θ)) := by fun_prop
  exact hlog.add hlinear

/-- Uniform quadratic cancellation of the exact spherical denominator's
normal linear term, on the entire critical family and every boundary angle. -/
theorem criticalBranch_native_denomLog_uniform_quadratic :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
      |Real.log (nativeBoundaryVerticalDenom (realizationCriticalParameter d) φ.toReal w) +
        realizationCriticalParameter d*w.1| ≤ C*‖w‖^2 := by
  obtain ⟨ε,C,hε,hC,hjets⟩ := compact_chart_jet_bound criticalBoundaryJointDenomLog
    criticalBoundaryMarks criticalBoundaryMarks_compact 2 (fun z hz => by
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact criticalBoundaryJointDenomLog_contDiffAt hc hc1)
  refine ⟨ε,C,hε,hC,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  let F : ℝ × ℝ → ℝ := fun v => criticalBoundaryJointDenomLog (z.1,q+v)
  let S : Set (ℝ × ℝ) := Metric.ball 0 ε
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 :=
    (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hlocal (v : ℝ × ℝ) (hv : v ∈ S) :
      ContDiffAt ℝ 3 F v ∧ ‖iteratedFDeriv ℝ 2 F v‖ ≤ C := by
    have hvnear : (z.1,q+v) ∈ Metric.thickening ε criticalBoundaryMarks := by
      apply Metric.mem_thickening_iff.mpr
      refine ⟨z,hz,?_⟩
      change dist (z.1,q+v) (z.1,q) < ε
      rw [Prod.dist_eq]
      have he : q+v-q = v := by abel
      simp only [dist_self,dist_eq_norm,he]
      simpa [S,Metric.mem_ball,dist_zero_right] using hv
    obtain ⟨hs,hj⟩ := hjets _ hvnear
    let P : ℝ × ℝ → ℝ := fun v => criticalBoundaryJointDenomLog (z.1,v)
    have hp : ContDiffAt ℝ 3 P (q+v) := hs.comp (q+v) (by fun_prop)
    have hf : ContDiffAt ℝ 3 F v := hp.comp v (by fun_prop)
    have hslice := BridgeScale.finite_slice_norm_le z.1 (q+v) 2 (hs.of_le (by norm_num))
    have htrans := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := P) 2 q v
    refine ⟨hf,?_⟩
    change ‖iteratedFDeriv ℝ 2 (fun v => P (q+v)) v‖ ≤ C
    rw [htrans]
    exact hslice.trans hj
  have he : F = (fun v : ℝ × ℝ => Real.log (nativeBoundaryVerticalDenom c θ v)+c*v.1+c*Real.artanh c) := by
    funext v
    dsimp [F,z,q,criticalBoundaryJointDenomLog,nativeBoundaryVerticalDenom]
    ring
  obtain ⟨_,hzero,hder⟩ := nativeBoundary_denomLog_zero_first_jet hc0 hc1 θ
  have hFder : fderiv ℝ F 0 = 0 := by
    rw [he]
    have heq : (fun v : ℝ × ℝ => Real.log (nativeBoundaryVerticalDenom c θ v)+c*v.1+c*Real.artanh c) =
        (fun v : ℝ × ℝ => c*Real.artanh c + (Real.log (nativeBoundaryVerticalDenom c θ v)+c*v.1)) := by funext; ring
    rw [heq]
    simp [hder]
  have hb (v : ℝ × ℝ) (hv : v ∈ S) : ‖fderiv ℝ (fderiv ℝ F) v‖ ≤ C := by
    have hi : ‖fderiv ℝ (fderiv ℝ F) v‖ = ‖iteratedFDeriv ℝ 2 F v‖ := by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    rw [hi]
    exact (hlocal v hv).2
  have hl (u : ℝ × ℝ) (hu : u ∈ S) (v : ℝ × ℝ) (hv : v ∈ S) :
      ‖fderiv ℝ F u-fderiv ℝ F v‖ ≤ C*‖u-v‖ :=
    (convex_ball (0:ℝ × ℝ) ε).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (((hlocal x hx).1).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hb hv hu
  have ht := convex_taylor_remainder_bound (convex_ball (0:ℝ × ℝ) ε) F
    (fun x hx => ((hlocal x hx).1).differentiableAt (by norm_num)) hC.le hl
    (Metric.mem_ball_self hε) hw
  rw [hFder] at ht
  simp only [zero_apply,sub_zero] at ht
  rw [he] at ht
  have hzlog : Real.log (nativeBoundaryVerticalDenom c θ 0) = 0 := by simpa using hzero
  simpa [hzlog,Real.norm_eq_abs] using ht


end SteklovLean.Realization.Finite
