module

public import SteklovLean.Realization.Finite.ArticleStackingCollarGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The vertical coordinate of the normal flow in a moved cut frame, up to an
error quadratic in the offset, the slope and the chart coordinates. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
private abbrev Box := Plane × ℝ

/-- The mark itself has vertical coordinate `-b/√(1+p²)`. -/
theorem cutVerticalChart_mark (θ b p : ℝ) :
    (cutVerticalChart (4/5) ((θ,(b,p)),0)).2 = -b/Real.sqrt (1+p^2) := by
  let X := articleHalfRecenteringQTranspose b p sphereChartXAxis
  have hx : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
  have e : cutCollarPoint (4/5) ((θ,(b,p)),0) = X := by
    change articleHalfRecenteringQTranspose b p (articleAnnulusInverseFrameLinear (4/5) θ 0
      (AnnulusGraph.endpoint (collarPhase (edgeMark (4/5) θ,0),(0:ℝ)))) = _
    rw [collarPhase_centre,(boundary_endpoint (by norm_num) (by norm_num) θ).2.1,
      articleAnnulusInverseFrameLinear_apply]
    exact congrArg (articleHalfRecenteringQTranspose b p)
      (articleAnnulusHalfCenterFrame_symm_center (by norm_num) (by norm_num) θ 0)
  change (sphereChartInverse (cutCollarPoint (4/5) ((θ,(b,p)),0))).ofLp 2 = _
  rw [e,sphereChartInverse_second_transverse_coord]
  have hn : ‖X‖ = 1 := (articleHalfRecenteringQTranspose_norm b p _).trans hx
  have h0 : X.ofLp 0 = articleHalfRecenteringCandidateFirst b := by
    simp [X,articleHalfRecenteringQTranspose,articleHalfRecenteringQColumn0,sphereChartXAxis,
      PiLp.inner_apply,Fin.sum_univ_three]
  have h2 : X.ofLp 2 = -(articleHalfRecenteringCandidateSine b)/Real.sqrt (1+p^2) := by
    simp [X,articleHalfRecenteringQTranspose,articleHalfRecenteringQColumn2,
      articleHalfRecenteringQMeridian,sphereChartXAxis,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  have hd : ‖X + sphereChartXAxis‖^2 = 2 + 2*articleHalfRecenteringCandidateFirst b := by
    rw [norm_add_sq_real,hn,hx]
    have : inner ℝ X sphereChartXAxis = X.ofLp 0 := by
      simp [sphereChartXAxis,PiLp.inner_apply,Fin.sum_univ_three]
    rw [this,h0]
    ring
  rw [hd,h2]
  have hp : 0 < Real.sqrt (1+p^2) := Real.sqrt_pos.mpr (by positivity)
  have hb : (0:ℝ) < 1+b^2/4 := by positivity
  have h4 : (0:ℝ) < 4+b^2 := by positivity
  unfold articleHalfRecenteringCandidateFirst articleHalfRecenteringCandidateSine
  field_simp
  ring

theorem mark_defect_bound (b p : ℝ) : |-b/Real.sqrt (1+p^2) + b| ≤ |b| * p^2 := by
  have hp : 0 < Real.sqrt (1+p^2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 1 ≤ Real.sqrt (1+p^2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p])
  have hs := Real.sq_sqrt (show 0 ≤ 1+p^2 by positivity)
  have e : -b/Real.sqrt (1+p^2) + b = b*((Real.sqrt (1+p^2)-1)/Real.sqrt (1+p^2)) := by
    field_simp
    ring
  rw [e,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
  rw [abs_of_nonneg (div_nonneg (by linarith) hp.le),div_le_iff₀ hp]
  nlinarith [sq_nonneg p]

/-- Chart variables: offset, slope, collar position and normal height. -/
abbrev Vars := Plane × Box

def defect (z : ℝ × Vars) : ℝ :=
  (cutVerticalChart (4/5) ((z.1,z.2.1),z.2.2)).2 - z.2.2.2 + z.2.1.1

theorem defect_smooth (θ : ℝ) : ContDiffAt ℝ ∞ defect (θ,0) := by
  have hm : ContDiffAt ℝ ∞ (fun z : ℝ × Vars => ((z.1,z.2.1),z.2.2)) (θ,0) := by fun_prop
  have h : ContDiffAt ℝ ∞ (fun z : ℝ × Vars => cutVerticalChart (4/5) ((z.1,z.2.1),z.2.2)) (θ,0) :=
    ContDiffAt.comp (g := cutVerticalChart (4/5))
      (f := fun z : ℝ × Vars => ((z.1,z.2.1),z.2.2)) (θ,0)
      (cutVerticalChart_smooth (by norm_num) (by norm_num) θ) hm
  exact (h.snd.sub (by fun_prop)).add (by fun_prop)

theorem defect_jet (θ : ℝ) :
    defect (θ,0) = 0 ∧ fderiv ℝ (fun v => defect (θ,v)) 0 = 0 := by
  have z0 : defect (θ,0) = 0 := by
    change (cutVerticalChart (4/5) ((θ,(0,0)),0)).2 - 0 + 0 = 0
    rw [cutVerticalChart_mark]
    simp
  refine ⟨z0,?_⟩
  have hs : ContDiffAt ℝ ∞ (fun v => defect (θ,v)) 0 :=
    ContDiffAt.comp (g := defect) (f := fun v : Vars => (θ,v)) 0 (defect_smooth θ) (by fun_prop)
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  let D := fderiv ℝ (fun v => defect (θ,v)) 0
  have d1 : D.comp (ContinuousLinearMap.inl ℝ Plane Box) = 0 := by
    have h1 : HasFDerivAt (fun q : Plane => defect (θ,(q,0)))
        (D.comp (ContinuousLinearMap.inl ℝ Plane Box)) 0 :=
      HasFDerivAt.comp (g := fun v => defect (θ,v)) (f := fun q : Plane => ((q,0) : Vars)) 0 hd
        (hasFDerivAt_prodMk_left (0:Plane) (0:Box))
    have h2 : HasFDerivAt (fun q : Plane => defect (θ,(q,0))) (0 : Plane →L[ℝ] ℝ) 0 := by
      apply Asymptotics.IsBigO.hasFDerivAt (n := 2) _ (by norm_num)
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [ball_mem_nhds (0:Plane) one_pos] with q hq
      have hq' : ‖q‖ < 1 := by simpa using hq
      have a1 : |q.1| ≤ ‖q‖ := norm_fst_le q
      have a2 : |q.2| ≤ ‖q‖ := norm_snd_le q
      have e : defect (θ,(q,0)) = -q.1/Real.sqrt (1+q.2^2) + q.1 := by
        change (cutVerticalChart (4/5) ((θ,(q.1,q.2)),0)).2 - 0 + q.1 = _
        rw [cutVerticalChart_mark,sub_zero]
      rw [e,sub_zero,Real.norm_eq_abs,one_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖q‖)]
      refine (mark_defect_bound _ _).trans ?_
      have h3 : q.2^2 ≤ ‖q‖^2 := by
        rw [← sq_abs q.2]
        exact pow_le_pow_left₀ (abs_nonneg _) a2 2
      calc |q.1| * q.2^2 ≤ 1*‖q‖^2 := mul_le_mul (a1.trans hq'.le) h3 (sq_nonneg _) zero_le_one
        _ = ‖q‖^2 := one_mul _
    exact h1.unique h2
  have d2 : D.comp (ContinuousLinearMap.inr ℝ Plane Box) = 0 := by
    have h1 : HasFDerivAt (fun x : Box => defect (θ,(0,x)))
        (D.comp (ContinuousLinearMap.inr ℝ Plane Box)) 0 :=
      HasFDerivAt.comp (g := fun v => defect (θ,v)) (f := fun x : Box => ((0,x) : Vars)) 0 hd
        (hasFDerivAt_prodMk_right (0:Plane) (0:Box))
    have hc : ContDiffAt ℝ ∞ (fun x : Box => cutVerticalChart (4/5) ((θ,(0,0)),x)) 0 :=
      ContDiffAt.comp (g := cutVerticalChart (4/5))
        (f := fun x : Box => (((θ,(0,0)),x) : (ℝ × Plane) × Box)) 0
        (cutVerticalChart_smooth (by norm_num) (by norm_num) θ) (by fun_prop)
    have hl := (hc.differentiableAt (by simp)).hasFDerivAt
    have el : fderiv ℝ (fun x : Box => cutVerticalChart (4/5) ((θ,(0,0)),x)) 0 =
        ContinuousLinearMap.id ℝ Box := by
      have := cutVerticalChart_linear (c := 4/5) (by norm_num) (by norm_num) θ
      rwa [one_smul] at this
    rw [el] at hl
    have h2 : HasFDerivAt (fun x : Box => defect (θ,(0,x))) (0 : Box →L[ℝ] ℝ) 0 := by
      have h3 := (hl.snd.sub (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:Box)))).add_const (0:ℝ)
      have e0 : (ContinuousLinearMap.snd ℝ Plane ℝ).comp (ContinuousLinearMap.id ℝ Box) -
          ContinuousLinearMap.snd ℝ Plane ℝ = 0 := by
        rw [ContinuousLinearMap.comp_id,sub_self]
      exact h3.congr_fderiv e0
    exact h1.unique h2
  change D = 0
  apply ContinuousLinearMap.ext
  intro v
  have e : v = ContinuousLinearMap.inl ℝ Plane Box v.1 + ContinuousLinearMap.inr ℝ Plane Box v.2 := by
    ext <;> simp
  rw [e,map_add]
  have h1 := congrArg (fun L : Plane →L[ℝ] ℝ => L v.1) d1
  have h2 := congrArg (fun L : Box →L[ℝ] ℝ => L v.2) d2
  change D (ContinuousLinearMap.inl ℝ Plane Box v.1) = 0 at h1
  change D (ContinuousLinearMap.inr ℝ Plane Box v.2) = 0 at h2
  rw [h1,h2,add_zero]
  rfl

/-- In the frame moved by `(b,p)`, a collar point with normal height `x.2` has
vertical coordinate `x.2 - b`, up to a quadratic error. -/
theorem cutVerticalChart_second :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (θ : Real.Angle) (b p s : ℝ) (x : Box), s < ε →
      |b| ≤ s → |p| ≤ s → ‖x‖ ≤ s →
      |(cutVerticalChart (4/5) ((θ.toReal,(b,p)),x)).2 - (x.2 - b)| ≤ C*s^2 := by
  let K : Set (ℝ × Vars) := (fun t : ℝ => (t,0)) '' Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨ε,C,hε,hC,H⟩ := compact_chart_jet_bound defect K hK 2
    (by rintro _ ⟨t,_,rfl⟩; exact defect_smooth t)
  refine ⟨ε,C,hε,hC,?_⟩
  intro θ b p s x hs hb hp hx
  let f : Vars → ℝ := fun v => defect (θ.toReal,v)
  have jet (v : Vars) (hv : v ∈ ball (0:Vars) ε) :
      ContDiffAt ℝ 3 f v ∧ ‖iteratedFDeriv ℝ 2 f v‖ ≤ C := by
    have hm : (θ.toReal,v) ∈ thickening ε K := by
      refine mem_thickening_iff.mpr ⟨(θ.toReal,0),
        ⟨_,abs_le.mp (Real.Angle.abs_toReal_le_pi θ),rfl⟩,?_⟩
      rw [Prod.dist_eq,dist_self]
      exact max_lt hε hv
    obtain ⟨h1,h2⟩ := H _ hm
    refine ⟨ContDiffAt.comp (g := defect) (f := fun v : Vars => (θ.toReal,v)) v
      (h1.of_le (by norm_num)) (by fun_prop),?_⟩
    exact (finite_slice_norm_le θ.toReal v 2 (h1.of_le (by norm_num))).trans h2
  have hb' (v : Vars) (hv : v ∈ ball (0:Vars) ε) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (jet v hv).2
  have hl (u : Vars) (hu : u ∈ ball (0:Vars) ε) (v : Vars) (hv : v ∈ ball (0:Vars) ε) :
      ‖fderiv ℝ f u-fderiv ℝ f v‖ ≤ C*‖u-v‖ :=
    (convex_ball (0:Vars) ε).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => ((jet x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) hb' hv hu
  let v : Vars := ((b,p),x)
  have hvs : ‖v‖ ≤ s := max_le (max_le hb hp) hx
  have hv : v ∈ ball (0:Vars) ε := by
    rw [mem_ball,dist_zero_right]
    exact hvs.trans_lt hs
  have ht := convex_taylor_remainder_bound (convex_ball (0:Vars) ε) f
    (fun y hy => (jet y hy).1.differentiableAt (by norm_num)) hC.le hl (mem_ball_self hε) hv
  obtain ⟨z0,dz⟩ := defect_jet θ.toReal
  have ht' : |f v| ≤ C*‖v‖^2 := by
    have e0 : f 0 = 0 := z0
    have e1 : fderiv ℝ f 0 = 0 := dz
    simpa [e0,e1,Real.norm_eq_abs] using ht
  have e : f v = (cutVerticalChart (4/5) ((θ.toReal,(b,p)),x)).2 - (x.2 - b) := by
    change (cutVerticalChart (4/5) ((θ.toReal,(b,p)),x)).2 - x.2 + b = _
    ring
  rw [← e]
  exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvs 2) hC.le)

/-- The same for a point of a sheet. -/
theorem stackCutHeight_second :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (θ : Real.Angle) (b p s : ℝ) (q : stackCylinder)
      (f : stackCylinder → ℝ), s < ε → |b| ≤ s → |p| ≤ s → ‖collarLift θ q‖ ≤ s → |f q| ≤ s →
      |stackCutHeight θ b p (outerSheet (4/5) f q) - (f q - b)| ≤ C*s^2 := by
  obtain ⟨ε,C,hε,hC,H⟩ := cutVerticalChart_second
  refine ⟨ε,C,hε,hC,fun θ b p s q f hs hb hp hq hf => ?_⟩
  rw [← stackVerticalChart_graph]
  exact H θ b p s (collarLift θ q,f q) hs hb hp (max_le hq hf)

end SteklovLean.Realization.Finite.BridgeScale
