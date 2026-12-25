module

public import SteklovLean.Realization.Finite.ArticleCollarChart
public import SteklovLean.Realization.Finite.BoundaryRadialReciprocalHessian

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Vertical coordinate of the auxiliary normal flow in the marked frame. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph (normalPhase endpoint)

private abbrev Mark := (ℝ × ℝ) × (ℝ × ℝ)
private abbrev Plane := ℝ × ℝ
private abbrev Box := Plane × ℝ

theorem boundary_normal_component {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    (articleAnnulusInverseFrameLinear c θ 0 (annulusNormal (Real.artanh c) θ)).ofLp 2 = 1 := by
  let m := articleAnnulusBoundaryChartDisplacement c
  have hs : Real.sqrt (1-c^2)^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  have hp : 1+m^2/4 ≠ 0 := by positivity
  have h₁ : articleHalfRecenteringCandidateFirst m = c := by
    unfold articleHalfRecenteringCandidateFirst
    rw [div_eq_iff hp]
    unfold m articleAnnulusBoundaryChartDisplacement
    field_simp
    nlinarith [congrArg (fun x : ℝ => c*x) hs]
  have h₂ : articleHalfRecenteringCandidateSine m = Real.sqrt (1-c^2) := by
    unfold articleHalfRecenteringCandidateSine
    rw [div_eq_iff hp]
    unfold m articleAnnulusBoundaryChartDisplacement
    field_simp
    ring_nf
    nlinarith [congrArg (fun x : ℝ => Real.sqrt (1-c^2)*x) hs]
  have hm : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hc1⟩
  rw [articleAnnulusInverseFrameLinear_apply,articleAnnulusHalfCenterFrame_inverse_apply]
  simp [articleHalfRecenteringQTranspose, articleHalfRecenteringQColumn2,
    articleHalfRecenteringQMeridian,← show m = articleAnnulusBoundaryChartDisplacement c from rfl,
    h₁,h₂,inner_add_right,inner_smul_right,sphereChartXAxis,
    EuclideanSpace.inner_single_right,articleAnnulusAzimuthRotation,annulusNormal,
    Real.cosh_artanh hm,Real.tanh_artanh hm]
  nlinarith [congrArg (fun x : ℝ => Real.sqrt (1-c^2)^2*x) (Real.sin_sq_add_cos_sq θ)]

private def vert := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

def verticalCollar (z : Mark × Box) : Box :=
  (z.2.1,vert (sphereChartInverse (articleAnnulusInverseFrameLinear z.1.1.1 z.1.1.2 0
    (endpoint (collarPhase z,z.2.2)))))

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
private theorem axis_ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
  intro e
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  norm_num [sphereChartXAxis] at h

include hc hc1 in
theorem verticalCollar_smooth (θ : ℝ) :
    ContDiffAt ℝ ∞ verticalCollar (edgeMark c θ,0) := by
  let x := (edgeMark c θ,(0 : Box))
  let A := fun z : Mark × Box => endpoint (collarPhase z,z.2.2)
  have hx : collarPhase x = normalPhase c (Real.artanh c,θ) := by simp [collarPhase,x,edgeMark]
  have hA : ContDiffAt ℝ ∞ A x := by
    have he : ContDiffAt ℝ ∞ endpoint (collarPhase x,x.2.2) := by
      rw [hx]; exact (boundary_endpoint hc hc1 θ).1
    exact he.comp x ((collarPhase_smooth hc hc1 θ).prodMk (by fun_prop :
      ContDiffAt ℝ ∞ (fun z : Mark × Box => z.2.2) x))
  have hm := (articleAnnulusBoundaryChartDisplacement_contDiffAt hc hc1).comp x
    (show ContDiffAt ℝ ∞ (fun z : Mark × Box => z.1.1.1) x by fun_prop)
  have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp x
    ((show ContDiffAt ℝ ∞ (fun z : Mark × Box => -z.1.1.2) x by fun_prop).prodMk hA)
  have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp x
    ((hm.prodMk (show ContDiffAt ℝ ∞ (fun _ : Mark × Box => (0:ℝ)) x by fun_prop)).prodMk hR)
  let W := fun z : Mark × Box => articleAnnulusInverseFrameLinear z.1.1.1 z.1.1.2 0 (A z)
  have hW : ContDiffAt ℝ ∞ W x := by
    simp only [W,articleAnnulusInverseFrameLinear_apply,articleAnnulusHalfCenterFrame_inverse_apply]
    exact hQ
  have he : W x = sphereChartXAxis := by
    unfold W A
    rw [hx]
    change articleAnnulusInverseFrameLinear c θ 0 (endpoint (_,0)) = _
    rw [(boundary_endpoint hc hc1 θ).2.1,articleAnnulusInverseFrameLinear_apply]
    exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
  have hi : ContDiffAt ℝ ∞ sphereChartInverse (W x) := by
    rw [he]
    exact (sphereChartInverse_contDiffAt_of_not_southPole _ axis_ne).of_le (by simp)
  exact (show ContDiffAt ℝ ∞ (fun z : Mark × Box => z.2.1) x by fun_prop).prodMk
    (vert.contDiff.contDiffAt.comp x (hi.comp x hW))

include hc hc1 in
theorem verticalCollar_base (θ : ℝ) :
    (fun w : Plane => (verticalCollar (edgeMark c θ,(w,0))).2) =ᶠ[𝓝 0]
      nativeBoundaryChartHeight c θ := by
  let x := (edgeMark c θ,(0 : Box))
  have h := annulus_boundary_norm_sq hc hc1 θ
  have hn := annulusNormal_unit (Real.artanh c) θ
  rw [real_inner_self_eq_norm_sq] at h hn
  have hx : collarPhase x = normalPhase c (Real.artanh c,θ) := by simp [collarPhase,x,edgeMark]
  have hK := AnnulusGraph.phase_ball (p := collarPhase x)
    (by rw [hx]; dsimp [normalPhase]; nlinarith [norm_nonneg (annulusPosition c (Real.artanh c) θ)])
    (by rw [hx]; dsimp [normalPhase]; nlinarith)
    (by rw [hx]; dsimp [normalPhase]; nlinarith)
  obtain ⟨η,hη,V,_,hV,β,_,h0,_,he⟩ := AnnulusGraph.compact_flow
  have ht : ContinuousAt (fun w : Plane => collarPhase (edgeMark c θ,(w,0))) 0 :=
    (collarPhase_smooth hc hc1 θ).continuousAt.comp (f := fun w : Plane => (edgeMark c θ,(w,(0:ℝ))))
      (show ContinuousAt (fun w : Plane => (edgeMark c θ,(w,(0:ℝ)))) 0 by fun_prop)
  filter_upwards [ht (ball_mem_nhds (collarPhase x) (show (0:ℝ)<1/4 by norm_num))]
    with w hw
  have hv := hV (hK (subset_closure hw))
  change vert (sphereChartInverse (articleAnnulusInverseFrameLinear c θ 0 (endpoint (collarPhase (edgeMark c θ,(w,0)),0)))) = _
  rw [(he _ hv 0 (by rw [abs_zero]; positivity)).1,h0 _ hv]
  rfl

include hc hc1 in
theorem verticalCollar_linear (θ : ℝ) :
    horizontalPartialDerivative verticalCollar (edgeMark c θ,0) =
      ContinuousLinearMap.id ℝ Box := by
  let F := fun w : Box => verticalCollar (edgeMark c θ,w)
  have hf : ContDiffAt ℝ ∞ F 0 := (verticalCollar_smooth hc hc1 θ).comp (0 : Box)
    (show ContDiffAt ℝ ∞ (fun w : Box => (edgeMark c θ,w)) 0 by fun_prop)
  have hder := (hf.differentiableAt (by simp)).hasFDerivAt
  let T := Real.artanh c
  let L := articleAnnulusInverseFrameLinear c θ 0
  have h₁ (w : Plane) : fderiv ℝ F 0 (w,0) = (w,0) := by
    let path := fun s : ℝ => (s • w,(0:ℝ))
    have hp : HasDerivAt path (w,0) 0 := by
      simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const w).prodMk
        (hasDerivAt_const (0:ℝ) (0:ℝ))
    have he : path 0 = 0 := by simp [path]
    have hd := (show HasFDerivAt F (fderiv ℝ F 0) (path 0) by rw [he]; exact hder).comp_hasDerivAt
      (f := path) 0 hp
    obtain ⟨hh,_,he⟩ := nativeBoundaryChartHeight_zero_first_jet hc hc1 θ
    have h := (hh.differentiableAt (by norm_num)).hasFDerivAt
    rw [he] at h
    have hp' : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    have hu := h.comp_hasDerivAt_of_eq 0 hp' (by simp)
    apply hd.unique
    apply (hp'.prodMk hu).congr_of_eventuallyEq
    have hw : Tendsto (fun s : ℝ => s • w) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun s : ℝ => s • w) 0 by fun_prop).tendsto
    filter_upwards [hw.eventually (verticalCollar_base hc hc1 θ)] with s hs
    exact Prod.ext rfl hs
  have h₂ : fderiv ℝ F 0 (0,1) = (0,1) := by
    have hpath : HasDerivAt (fun s : ℝ => ((0,s) : Box)) (0,1) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:Plane)).prodMk (hasDerivAt_id (0:ℝ))
    apply (hder.comp_hasDerivAt (f := fun s : ℝ => ((0,s):Box)) 0 hpath).unique
    let Z := fun s : ℝ => endpoint (normalPhase c (T,θ),s)
    have he : (F ∘ fun s : ℝ => ((0,s):Box)) =
        fun s => ((0:Plane),vert (sphereChartInverse (L (Z s)))) := by
      funext s
      change ((0:Plane),vert (sphereChartInverse (L (endpoint (normalPhase c (T+0,θ+0),s))))) = _
      rw [add_zero,add_zero]
    rw [he]
    have hz : L (Z 0) = sphereChartXAxis := by
      unfold Z L
      rw [(boundary_endpoint hc hc1 θ).2.1,articleAnnulusInverseFrameLinear_apply]
      exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
    have hi : HasFDerivAt sphereChartInverse (ContinuousLinearMap.id ℝ ExteriorAmbient)
        ((L ∘ Z) 0) := by
      rw [Function.comp_apply,hz,← sphereChartInverse_fderiv_XAxis]
      exact ((sphereChartInverse_contDiffAt_of_not_southPole _ axis_ne).differentiableAt
        (by simp)).hasFDerivAt
    have hu := vert.hasFDerivAt.comp_hasDerivAt 0 (hi.comp_hasDerivAt 0
      (L.hasFDerivAt.comp_hasDerivAt 0 (boundary_endpoint hc hc1 θ).2.2))
    change HasDerivAt _ (vert (L (annulusNormal T θ))) _ at hu
    have hn : vert (L (annulusNormal T θ)) = 1 := boundary_normal_component hc hc1 θ
    rw [hn] at hu
    exact (hasDerivAt_const (0:ℝ) (0:Plane)).prodMk hu
  change fderiv ℝ F 0 = _
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = (w.1,(0:ℝ))+w.2 • ((0,1):Box) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add,map_smul,h₁,h₂]
  ext <;> simp

theorem uniform_verticalCollar_error :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1/2 →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (x y : Box), ‖x‖ < ε → ‖y‖ < ε →
      |(verticalCollar (edgeMark c θ.toReal,y)).2 - (verticalCollar (edgeMark c θ.toReal,x)).2 -
        (y.2-x.2)| ≤ 1/4 * ‖y-x‖ := by
  let K := (fun z : Mark => (z,(0:Box))) '' criticalBoundaryMarks
  have hK : IsCompact K := criticalBoundaryMarks_compact.image (continuous_id.prodMk continuous_const)
  obtain ⟨ε,hε,H⟩ := uniform_horizontal_linearization verticalCollar
    (fun _ => 1) continuous_const K hK (by norm_num : (0:ℝ)<1/2)
    (by
      rintro _ ⟨⟨⟨c,a⟩,q⟩,hz,rfl⟩
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      dsimp at hq
      subst q
      exact verticalCollar_smooth hc hc1 a)
    (by
      rintro _ ⟨⟨⟨c,a⟩,q⟩,hz,rfl⟩
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      dsimp at hq
      subst q
      rw [one_smul]; exact verticalCollar_linear hc hc1 a)
    (by rintro _ ⟨z,hz,rfl⟩; norm_num)
  refine ⟨ε,hε,?_⟩
  intro d hd hd1 c θ x y hx hy
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  have hcsq : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  let z := edgeMark c θ.toReal
  have hz : z ∈ criticalBoundaryMarks :=
    ⟨(c,θ.toReal),⟨⟨hc,hchi⟩,abs_le.mp (Real.Angle.abs_toReal_le_pi θ)⟩,rfl⟩
  have h := H (z,0) ⟨z,hz,rfl⟩ x (by simpa [mem_ball] using hx)
    y (by simpa [mem_ball] using hy)
  rw [one_smul] at h
  have hh := (norm_snd_le _).trans h
  norm_num [Prod.snd_sub] at hh
  exact hh

theorem verticalCollar_order :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1/2 →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (x y : Box), ‖x‖ < ε → ‖y‖ < ε →
      (collarChart (edgeMark c θ.toReal,y)).1 = (collarChart (edgeMark c θ.toReal,x)).1 →
      ‖y.1-x.1‖ ≤ |y.2-x.2| ∧
      |(verticalCollar (edgeMark c θ.toReal,y)).2 - (verticalCollar (edgeMark c θ.toReal,x)).2 -
        (y.2-x.2)| ≤ 1/4 * |y.2-x.2| := by
  obtain ⟨r,hr,H⟩ := uniform_collarChart
  obtain ⟨s,hs,G⟩ := uniform_verticalCollar_error
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro d hd hd1 c θ x y hx hy he
  have hu : ‖y.1-x.1‖ ≤ |y.2-x.2| := by
    by_contra! hn
    have h := H hd hd1 θ x y (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1 hn.le
    rw [he,sub_self,norm_zero] at h
    linarith [abs_nonneg (y.2-x.2)]
  have h := G hd hd1 θ x y (lt_min_iff.mp hx).2 (lt_min_iff.mp hy).2
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_eq_right hu] at h
  exact ⟨hu,h⟩

end SteklovLean.Realization.Finite.BridgeScale
