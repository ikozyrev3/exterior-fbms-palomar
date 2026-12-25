module

public import SteklovLean.Realization.Finite.ArticleEdgeChart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The horizontal projection in the half-bridge frame, with a variable normal height. -/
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
def proj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))

def collarPhase (z : Mark × Box) :=
  normalPhase z.1.1.1 (z.1.2+z.2.1)

def collarChart (z : Mark × Box) : Box :=
  let c := z.1.1.1
  let X := endpoint (collarPhase z,z.2.2)
  (proj (sphereChartInverse (articleAnnulusInverseFrameLinear c z.1.1.2 0 X)),c*z.2.2)

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)

include hc hc1 in
theorem collarPhase_smooth (θ : ℝ) :
    ContDiffAt ℝ ∞ collarPhase (edgeMark c θ,0) := by
  let g := fun z : Mark × Box => ((z.1.1,z.1.2+z.2.1),(0 : Plane))
  have hg : g (edgeMark c θ,0) = (edgeMark c θ,0) := by simp [g,edgeMark]
  have hh : ContDiffAt ℝ ∞ edgePhase (g (edgeMark c θ,0)) := by
    rw [hg]; exact edgePhase_smooth hc hc1 θ
  have he : collarPhase = edgePhase ∘ g := by
    funext z; simp [collarPhase,edgePhase,g]; rfl
  rw [he]
  exact hh.comp _ (by unfold g; fun_prop)

private theorem axis_ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
  intro e
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  norm_num [sphereChartXAxis] at h

include hc hc1 in
theorem collarChart_smooth (θ : ℝ) :
    ContDiffAt ℝ ∞ collarChart (edgeMark c θ,0) := by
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
  exact (proj.contDiff.contDiffAt.comp x (hi.comp x hW)).prodMk
    (show ContDiffAt ℝ ∞ (fun z : Mark × Box => z.1.1.1*z.2.2) x by fun_prop)

include hc hc1 in
theorem collarChart_base (θ : ℝ) :
    (fun w : Plane => (collarChart (edgeMark c θ,(w,0))).1) =ᶠ[𝓝 0]
      fun w => articleHorizontalProjection (articleAnnulusVerticalParam c θ)
        ((Real.artanh c,θ)+w) := by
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
  change proj (sphereChartInverse (articleAnnulusInverseFrameLinear c θ 0 (endpoint (collarPhase (edgeMark c θ,(w,0)),0)))) = _
  rw [(he _ hv 0 (by rw [abs_zero]; positivity)).1,h0 _ hv]
  rfl

include hc hc1 in
theorem collarChart_linear (θ : ℝ) :
    horizontalPartialDerivative collarChart (edgeMark c θ,0) =
      c • ContinuousLinearMap.id ℝ Box := by
  let F := fun w : Box => collarChart (edgeMark c θ,w)
  have hf : ContDiffAt ℝ ∞ F 0 := (collarChart_smooth hc hc1 θ).comp (0 : Box)
    (show ContDiffAt ℝ ∞ (fun w : Box => (edgeMark c θ,w)) 0 by fun_prop)
  have hder := (hf.differentiableAt (by simp)).hasFDerivAt
  let T := Real.artanh c
  let L := articleAnnulusInverseFrameLinear c θ 0
  have h₁ (w : Plane) : fderiv ℝ F 0 (w,0) = (c • w,0) := by
    let path := fun s : ℝ => (s • w,(0:ℝ))
    have hp : HasDerivAt path (w,0) 0 := by
      simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const w).prodMk
        (hasDerivAt_const (0:ℝ) (0:ℝ))
    have he : path 0 = 0 := by simp [path]
    have hd := (show HasFDerivAt F (fderiv ℝ F 0) (path 0) by rw [he]; exact hder).comp_hasDerivAt
      (f := path) 0 hp
    apply hd.unique
    have ht : HasDerivAt (fun s : ℝ => (T,θ)+s • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add (T,θ)
    have h := articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ
    have H : HasFDerivAt (articleHorizontalProjection (articleAnnulusVerticalParam c θ)) (c • ContinuousLinearMap.id ℝ Plane) ((T,θ)+(0:ℝ) • w) := by
      simp only [zero_smul,add_zero]
      exact h
    have hu := H.comp_hasDerivAt (f := fun s : ℝ => (T,θ)+s • w) 0 ht
    apply (hu.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).congr_of_eventuallyEq
    have hw : Tendsto (fun s : ℝ => s • w) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun s : ℝ => s • w) 0 by fun_prop).tendsto
    filter_upwards [hw.eventually (collarChart_base hc hc1 θ)] with s hs
    exact Prod.ext hs (mul_zero c)
  have h₂ : fderiv ℝ F 0 (0,1) = (0,c) := by
    have hpath : HasDerivAt (fun s : ℝ => ((0,s) : Box)) (0,1) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:Plane)).prodMk (hasDerivAt_id (0:ℝ))
    apply (hder.comp_hasDerivAt (f := fun s : ℝ => ((0,s):Box)) 0 hpath).unique
    let Z := fun s : ℝ => endpoint (normalPhase c (T,θ),s)
    have he : (F ∘ fun s : ℝ => ((0,s):Box)) =
        fun s => (proj (sphereChartInverse (L (Z s))),c*s) := by
      funext s
      change (proj (sphereChartInverse (L (endpoint (normalPhase c (T+0,θ+0),s)))),c*s) = _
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
    have hn : proj (L (annulusNormal T θ)) = 0 := by
      let R := (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm.trans
        (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0)
      have ht : inner ℝ (L (annulusNormal T θ)) (L (annulusTimeVector c T θ)) = 0 :=
        (R.inner_map_map _ _).trans (annulusNormal_inner_time hc hc1 T θ)
      have h : inner ℝ (L (annulusNormal T θ)) (L (annulusAngleVector c T θ)) = 0 :=
        (R.inner_map_map _ _).trans (annulusNormal_inner_angle hc hc1 T θ)
      have ha := (articleActualAnnulusChart_angle_hasDerivAt hc hc1 θ 0).unique
        (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ)
      change L (annulusAngleVector c T θ) = _ at ha
      rw [ha,inner_smul_right,EuclideanSpace.inner_single_right] at h
      have hb := (articleActualAnnulusChart_time_hasDerivAt hc hc1 θ 0).unique
        (articleActualAnnulusChart_time_derivative_eq hc hc1 θ 0)
      change L (annulusTimeVector c T θ) = _ at hb
      rw [hb,inner_smul_right,sphereChartXAxis,EuclideanSpace.inner_single_right] at ht
      exact Prod.ext (by simpa [proj,hc.ne'] using ht) (by simpa [proj,hc.ne'] using h)
    have hu := proj.hasFDerivAt.comp_hasDerivAt 0 (hi.comp_hasDerivAt 0
      (L.hasFDerivAt.comp_hasDerivAt 0 (boundary_endpoint hc hc1 θ).2.2))
    change HasDerivAt _ (proj (L (annulusNormal T θ))) _ at hu
    rw [hn] at hu
    exact hu.prodMk (by simpa using (hasDerivAt_id (0:ℝ)).const_mul c)
  change fderiv ℝ F 0 = _
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = (w.1,(0:ℝ))+w.2 • ((0,1):Box) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add,map_smul,h₁,h₂]
  ext <;> simp [mul_comm]

theorem uniform_collarChart_error {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1/2 →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (x y : (ℝ × ℝ) × ℝ), ‖x‖ < ε → ‖y‖ < ε →
      ‖(collarChart (edgeMark c θ.toReal,y)).1 - (collarChart (edgeMark c θ.toReal,x)).1 -
        c • (y.1-x.1)‖ ≤ m/2 * ‖y-x‖ := by
  let K := (fun z : Mark => (z,(0:Box))) '' criticalBoundaryMarks
  have hK : IsCompact K := criticalBoundaryMarks_compact.image (continuous_id.prodMk continuous_const)
  obtain ⟨ε,hε,H⟩ := uniform_horizontal_linearization collarChart
    (fun z => z.1.1) continuous_fst.fst K hK hm
    (by
      rintro _ ⟨⟨⟨c,a⟩,q⟩,hz,rfl⟩
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      dsimp at hq
      subst q
      exact collarChart_smooth hc hc1 a)
    (by
      rintro _ ⟨⟨⟨c,a⟩,q⟩,hz,rfl⟩
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      dsimp at hq
      subst q
      exact collarChart_linear hc hc1 a)
    (by rintro _ ⟨z,hz,rfl⟩; exact hm1.trans (criticalBoundaryMarks_valid hz).2.2.2)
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
  exact (norm_fst_le _).trans h

theorem uniform_collarChart :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1/2 →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (x y : (ℝ × ℝ) × ℝ), ‖x‖ < ε → ‖y‖ < ε →
      |y.2-x.2| ≤ ‖y.1-x.1‖ →
      ‖y.1-x.1‖ / 4 ≤ ‖(collarChart (edgeMark c θ.toReal,y)).1 -
        (collarChart (edgeMark c θ.toReal,x)).1‖ := by
  obtain ⟨ε,hε,H⟩ := uniform_collarChart_error (half_pos one_pos) le_rfl
  refine ⟨ε,hε,?_⟩
  intro d hd hd1 c θ x y hx hy hxy
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  let z := edgeMark c θ.toReal
  have hh := H hd hd1 θ x y hx hy
  let u := (collarChart (z,y)).1 - (collarChart (z,x)).1
  change ‖u - c • (y.1-x.1)‖ ≤ 1/2/2*‖y-x‖ at hh
  have hn : ‖y-x‖ = ‖y.1-x.1‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_eq_left hxy]
  rw [hn] at hh
  have hu := norm_sub_norm_le (c • (y.1-x.1)) u
  rw [norm_sub_rev (c • (y.1-x.1)) u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ c)] at hu
  change _ ≤ ‖u‖
  linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg (y.1-x.1))]

end SteklovLean.Realization.Finite.BridgeScale
