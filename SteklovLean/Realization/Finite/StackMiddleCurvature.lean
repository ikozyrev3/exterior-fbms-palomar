module

public import SteklovLean.Realization.Finite.StackDefect

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Curvature of the recentred middle graphs of the stacking

The recentred middle graph is, in the sphere, an isometric image of the vertical lift of the midpoint
field. Hence its mean curvature is `±defect`, and it is of second order in the coefficients.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem uniform_near {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K) {P : X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, P z) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ z, dist z x < ε → P z := by
  obtain ⟨ε,hε,H⟩ := hK.exists_thickening_subset_open (isOpen_interior (s := {z | P z}))
    fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  refine ⟨ε,hε,fun x hx z hz => ?_⟩
  have m := interior_subset (H (mem_thickening_iff.mpr ⟨x,hx,hz⟩))
  exact m

/-- A continuous right inverse of a smooth map with invertible derivative is smooth. -/
theorem right_inverse_smooth_of_continuous {H X : Plane → Plane} {y : Plane} (hH : ContDiffAt ℝ ∞ H (X y))
    (inj : Function.Injective (fderiv ℝ H (X y)).toLinearMap) (hX : ContinuousAt X y)
    (e : ∀ᶠ z in 𝓝 y, H (X z) = z) : ContDiffAt ℝ ∞ X y := by
  let A := fderiv ℝ H (X y)
  have dH : HasFDerivAt H A (X y) := (hH.differentiableAt (by simp)).hasFDerivAt
  have sur : Function.Surjective A.toLinearMap := LinearMap.injective_iff_surjective.mp inj
  let i := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have di : HasFDerivAt H (i : Plane →L[ℝ] Plane) (X y) := dH
  have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg := hH.to_localInverse di n0
  rw [e.self_of_nhds] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [hX.eventually (hH.hasStrictFDerivAt' di n0).eventually_left_inverse,e] with z h1 h2
  rw [h2] at h1
  exact h1.symm

variable {W : Plane → Plane} {δ : ℝ} {J : Type} [Fintype J]

/-- The lifted point over `x`, before recentring. -/
def liftPoint (W : Plane → Plane) (ζ : MiddleParam J) (x : Plane) : ExteriorAmbient :=
  articleVerticalGraphLift (fun y => markBase W y+middleHeight W (ζ,y)) x

theorem lifted_eq (h : marksInverse W δ) (ζ : MiddleParam J) {x : Plane} (hx : x ∈ ball (0:Plane) δ) :
    lifted W (ζ,(stackTime,0)+W x) = sphereChart (liftPoint W ζ x) := by
  have i := (h.inverse 0 x (ball_subset_closedBall hx)).1
  have b : basePoint (W x) = articleVerticalProductCLM (x,markBase W x) := by
    unfold basePoint markBase
    rw [i]
  have e : ((stackTime,0) : Plane)+W x-(stackTime,0) = W x := add_sub_cancel_left _ _
  change sphereChart (basePoint (((stackTime,0) : Plane)+W x-(stackTime,0))+
    (liftFactor W (((stackTime,0) : Plane)+W x-(stackTime,0))*
      middleField (ζ,((stackTime,0) : Plane)+W x-(stackTime,0))) • EuclideanSpace.single 2 1) = _
  rw [e,b]
  unfold liftFactor
  rw [i]
  congr 1
  unfold liftPoint articleVerticalGraphLift middleHeight
  ext k
  fin_cases k <;> simp [articleVerticalProductCLM]

theorem liftPoint_continuous (h : marksInverse W δ) (ψ : J → ℝ) (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ContinuousAt (fun z : MiddleFrame J × Plane => liftPoint W z.1.2 z.2) (((0,0),(0,(0,ψ))),0) ∧
      liftPoint (J := J) W (0,(0,ψ)) 0 = 0 := by
  let x : MiddleFrame J × Plane := (((0,0),(0,(0,ψ))),0)
  have h1 : ContinuousAt (fun z : MiddleFrame J × Plane => markBase W z.2) x :=
    ContinuousAt.comp (g := markBase W) (f := fun z : MiddleFrame J × Plane => z.2)
      (markBase_jet h).1.continuousAt continuousAt_snd
  have h2 : ContinuousAt (fun z : MiddleFrame J × Plane => middleHeight W (z.1.2,z.2)) x :=
    ContinuousAt.comp (g := middleHeight (J := J) W) (f := fun z : MiddleFrame J × Plane => (z.1.2,z.2))
      (middleHeight_smooth h 0 0 ψ hψ).continuousAt (by fun_prop)
  refine ⟨articleVerticalProductCLM.continuous.continuousAt.comp (continuousAt_snd.prodMk (h1.add h2)),?_⟩
  unfold liftPoint articleVerticalGraphLift
  dsimp only
  rw [(markBase_jet h).2.1,middleHeight_trivial,add_zero]
  exact map_zero _

theorem lifted_det (h : marksInverse W δ) (ψ : J → ℝ) (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ∀ᶠ w in 𝓝 (((0,(0,ψ)),(stackTime,0)) : MiddleParam J × Plane),
      0 < detJet (jet 0 (fun y => lifted (J := J) W (w.1,y)) w.2.1 w.2.2 1) := by
  let p0 : Plane := (stackTime,0)
  let w₀ : MiddleParam J × Plane := ((0,(0,ψ)),p0)
  have sj : ContDiffAt ℝ 3 (fun w : MiddleParam J × Plane =>
      jet 0 (fun y => lifted (J := J) W (w.1,y)) w.2.1 w.2.2 1) w₀ :=
    jet_smooth (n := fun _ => 0) (x := w₀)
      (contDiffAt_infty.mp (lifted_smooth h 0 0 ψ hψ ⟨rfl,rfl⟩) 5) contDiffAt_const
  have c : ContinuousAt (fun w : MiddleParam J × Plane =>
      detJet (jet 0 (fun y => lifted (J := J) W (w.1,y)) w.2.1 w.2.2 1)) w₀ :=
    ContinuousAt.comp (g := detJet) det_smooth.continuous.continuousAt sj.continuousAt
  refine c.eventually_const_lt ?_
  have e : (fun y => lifted (J := J) W ((0,(0,ψ)),y)) =ᶠ[𝓝 p0]
      fun y => markFrame (annulusPosition (4/5) y.1 y.2) := by
    filter_upwards [lifted_base h] with y hy
    rw [lifted_zero,hy]
  have sP : ContDiffAt ℝ 2 (fun y : Plane => markFrame (annulusPosition (4/5) y.1 y.2)) p0 :=
    markFrame.contDiff.contDiffAt.comp p0 (contDiffAt_infty.mp (global_phase_smooth (4/5) p0).fst 2)
  have m := (moved_regular (p := p0) radius_near.self_of_nhds.le).1
  rw [← jet_congr _ e sP] at m
  exact m

/-- All conditions on the parameters and the point, near the mark. -/
structure GoodPoint (W : Plane → Plane) (δ η : ℝ) (V : Set Plane) (z : MiddleFrame J × Plane) : Prop where
  smooth : ContDiffAt ℝ ∞ (middleSurface (J := J) W) z
  slope : ‖((ContinuousLinearMap.fst ℝ Plane ℝ).comp (fderiv ℝ (middleSurface (J := J) W) z)).comp
    (ContinuousLinearMap.inr ℝ (MiddleFrame J) Plane)-ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2
  lift : ContDiffAt ℝ 2 (lifted (J := J) W) (z.1.2,(stackTime,0)+W z.2)
  det : 0 < detJet (jet 0 (fun y => lifted (J := J) W (z.1.2,y)) ((stackTime,0)+W z.2).1
    ((stackTime,0)+W z.2).2 1)
  axis : articleHalfRecenteringQTranspose z.1.1.1 z.1.1.2 (sphereChart (liftPoint W z.1.2 z.2)) +
    sphereChartXAxis ≠ 0
  denom : 0 < sphereChartDenom (liftPoint W z.1.2 z.2)
  marks : ContDiffAt ℝ ∞ W z.2
  mem : z.2 ∈ ball (0:Plane) δ
  close : (stackTime,0)+W z.2 ∈ ball ((stackTime,0) : Plane) η
  dom : z.2 ∈ V

theorem good_near (h : marksInverse W δ) {η : ℝ} (hη : 0 < η) {V : Set Plane} (hV : V ∈ 𝓝 0) (ψ : J → ℝ)
    (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ∀ᶠ z in 𝓝 ((((0,0),(0,(0,ψ))),0) : MiddleFrame J × Plane), GoodPoint W δ η V z := by
  let x : MiddleFrame J × Plane := (((0,0),(0,(0,ψ))),0)
  let p0 : Plane := (stackTime,0)
  have t2 : ContinuousAt (fun z : MiddleFrame J × Plane => z.2) x := continuousAt_snd
  have cW : ContinuousAt (fun z : MiddleFrame J × Plane => W z.2) x :=
    ContinuousAt.comp (g := W) h.smooth.continuousAt t2
  obtain ⟨cL,L0⟩ := liftPoint_continuous h ψ hψ
  have sS := middleSurface_smooth (J := J) h ψ hψ
  have slope : ∀ᶠ z in 𝓝 x, ‖((ContinuousLinearMap.fst ℝ Plane ℝ).comp (fderiv ℝ (middleSurface (J := J) W) z)).comp
      (ContinuousLinearMap.inr ℝ (MiddleFrame J) Plane)-ContinuousLinearMap.id ℝ Plane‖ < 1/2 := by
    have c : ContinuousAt (fun z => ((ContinuousLinearMap.fst ℝ Plane ℝ).comp
        (fderiv ℝ (middleSurface (J := J) W) z)).comp (ContinuousLinearMap.inr ℝ (MiddleFrame J) Plane)-
          ContinuousLinearMap.id ℝ Plane) x :=
      ((continuousAt_const.clm_comp (sS.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp
        continuousAt_const).sub continuousAt_const
    refine c.norm.eventually_lt_const ?_
    have sl : HasFDerivAt (fun y : Plane => ((x.1,y) : MiddleFrame J × Plane))
        (ContinuousLinearMap.inr ℝ (MiddleFrame J) Plane) 0 :=
      (hasFDerivAt_const x.1 (0:Plane)).prodMk (hasFDerivAt_id (0:Plane))
    have d := (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp (0:Plane)
      ((sS.differentiableAt (by simp)).hasFDerivAt.comp (0:Plane) sl)
    have i := (hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).congr_of_eventuallyEq
      ((middleSurface_trivial (J := J) h ψ).mono fun y hy => congrArg Prod.fst hy)
    have e := d.unique i
    have e' : ((ContinuousLinearMap.fst ℝ Plane ℝ).comp (fderiv ℝ (middleSurface (J := J) W) x)).comp
      (ContinuousLinearMap.inr ℝ (MiddleFrame J) Plane) = ContinuousLinearMap.id ℝ Plane := e
    dsimp only
    rw [e',sub_self,norm_zero]
    norm_num
  let g : MiddleFrame J × Plane → MiddleParam J × Plane := fun z => (z.1.2,p0+W z.2)
  have cg : ContinuousAt g x :=
    (show ContinuousAt (fun z : MiddleFrame J × Plane => z.1.2) x by fun_prop).prodMk
      (continuousAt_const.add cW)
  have g0 : g x = ((0,(0,ψ)),p0) := by
    change ((0,(0,ψ)),p0+W 0) = _
    rw [h.zero,add_zero]
  have sL := lifted_smooth h 0 0 ψ hψ ⟨rfl,rfl⟩
  have lift : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 (lifted (J := J) W) (g z) := by
    refine cg.eventually ?_
    rw [g0]
    exact (contDiffAt_infty.mp sL 2).eventually (by simp)
  have det : ∀ᶠ z in 𝓝 x, 0 < detJet (jet 0 (fun y => lifted (J := J) W ((g z).1,y)) (g z).2.1 (g z).2.2 1) := by
    have m := lifted_det (J := J) h ψ hψ
    rw [← g0] at m
    exact cg.eventually m
  have cc : ContinuousAt (fun z : MiddleFrame J × Plane => sphereChart (liftPoint W z.1.2 z.2)) x := by
    refine ContinuousAt.comp (g := sphereChart) (f := fun z : MiddleFrame J × Plane =>
      liftPoint W z.1.2 z.2) ?_ cL
    change ContinuousAt sphereChart (liftPoint (J := J) W (0,(0,ψ)) 0)
    rw [L0]
    exact chart_zero_smooth.continuousAt
  have axis : ∀ᶠ z in 𝓝 x, articleHalfRecenteringQTranspose z.1.1.1 z.1.1.2
      (sphereChart (liftPoint W z.1.2 z.2))+sphereChartXAxis ≠ 0 := by
    have c : ContinuousAt (fun z : MiddleFrame J × Plane => articleHalfRecenteringQTranspose z.1.1.1 z.1.1.2
        (sphereChart (liftPoint W z.1.2 z.2))+sphereChartXAxis) x := by
      refine ContinuousAt.add ?_ continuousAt_const
      exact ContinuousAt.comp (g := fun w : Plane × ExteriorAmbient =>
        articleHalfRecenteringQTranspose w.1.1 w.1.2 w.2)
        (f := fun z : MiddleFrame J × Plane => (z.1.1,sphereChart (liftPoint W z.1.2 z.2)))
        articleHalfRecenteringQTranspose_joint_contDiff.continuous.continuousAt
        ((show ContinuousAt (fun z : MiddleFrame J × Plane => z.1.1) x by fun_prop).prodMk cc)
    refine c.eventually_ne ?_
    change articleHalfRecenteringQTranspose 0 0 (sphereChart (liftPoint (J := J) W (0,(0,ψ)) 0))+
      sphereChartXAxis ≠ 0
    rw [L0,sphereChart_zero,articleHalfRecenteringQTranspose_zero_parameters]
    intro e
    have := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
    norm_num [sphereChartXAxis] at this
  have denom : ∀ᶠ z : MiddleFrame J × Plane in 𝓝 x, 0 < sphereChartDenom (liftPoint W z.1.2 z.2) := by
    have cn := cL.norm
    filter_upwards [cn.eventually_lt_const (show ‖liftPoint (J := J) W (0,(0,ψ)) 0‖ < 1 by
      rw [L0,norm_zero]; exact one_pos)] with z hz
    exact sphereChartDenom_pos_of_norm_lt_one _ hz
  have close : ∀ᶠ z in 𝓝 x, (g z).2 ∈ ball p0 η := by
    refine cg.snd.eventually ?_
    change ∀ᶠ y in 𝓝 (g x).2, y ∈ ball p0 η
    rw [g0]
    exact ball_mem_nhds _ hη
  filter_upwards [middleSurface_near h ψ hψ,slope,lift,det,axis,denom,t2.eventually h.near,
    t2.eventually (ball_mem_nhds (0:Plane) h.pos),close,t2.eventually hV] with z a b c d e f g i j k
  exact ⟨a,b.le,c,d,e,f,g.1,i,j,k⟩

/-- Positivity of the reference normal, near the mark. -/
theorem sign_near (h : marksInverse W δ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ᶠ v in 𝓝 (((0,0),(0,0)) : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ))),
      0 < σ*⟪articleHalfRecenteringQTranspose v.1.1.1 v.1.1.2
        (markFrame (annulusNormal ((stackTime,0)+W v.1.2).1 ((stackTime,0)+W v.1.2).2)),
        fderiv ℝ sphereChart v.2.1 (heightGraphUnitNormal v.2.2)⟫ := by
  obtain ⟨σ,hσ,sp⟩ := lifted_speed h
  refine ⟨σ,hσ,?_⟩
  let p0 : Plane := (stackTime,0)
  let v0 : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) := ((0,0),(0,0))
  have cW : ContinuousAt (fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) => p0+W v.1.2) v0 :=
    continuousAt_const.add (ContinuousAt.comp (g := W) (f := fun v : (Plane × Plane) ×
      (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) => v.1.2) h.smooth.continuousAt (by fun_prop))
  have cn : ContinuousAt (fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) =>
      markFrame (annulusNormal (p0+W v.1.2).1 (p0+W v.1.2).2)) v0 :=
    markFrame.continuous.continuousAt.comp (ContinuousAt.comp (g := fun q : Plane => annulusNormal q.1 q.2)
      (f := fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) => p0+W v.1.2)
      (global_phase_smooth (4/5) (p0+W 0)).continuousAt.snd cW)
  have c1 : ContinuousAt (fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) =>
      articleHalfRecenteringQTranspose v.1.1.1 v.1.1.2
        (markFrame (annulusNormal (p0+W v.1.2).1 (p0+W v.1.2).2))) v0 :=
    ContinuousAt.comp (g := fun w : Plane × ExteriorAmbient =>
      articleHalfRecenteringQTranspose w.1.1 w.1.2 w.2)
      (f := fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) =>
        (v.1.1,markFrame (annulusNormal (p0+W v.1.2).1 (p0+W v.1.2).2)))
      articleHalfRecenteringQTranspose_joint_contDiff.continuous.continuousAt
      ((show ContinuousAt (fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) => v.1.1) v0
        by fun_prop).prodMk cn)
  have c2 : ContinuousAt (fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) =>
      fderiv ℝ sphereChart v.2.1) v0 :=
    ContinuousAt.comp (g := fderiv ℝ sphereChart) (f := fun v : (Plane × Plane) ×
      (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) => v.2.1)
      (chart_zero_smooth.fderiv_right (m := 0) (by simp)).continuousAt (by fun_prop)
  have c3 : ContinuousAt (fun v : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ)) =>
      heightGraphUnitNormal v.2.2) v0 :=
    continuous_heightGraphUnitNormal.continuousAt.comp (by fun_prop)
  refine (continuousAt_const.mul (c1.inner (𝕜 := ℝ) (c2.clm_apply c3))).eventually_const_lt ?_
  change 0 < σ*⟪articleHalfRecenteringQTranspose 0 0 (markFrame (annulusNormal (p0+W 0).1 (p0+W 0).2)),
    fderiv ℝ sphereChart 0 (heightGraphUnitNormal 0)⟫
  have k := sp.self_of_nhds
  rw [sub_self,basePoint_zero h] at k
  have f1 : liftFactor W 0 = 1 := by
    unfold liftFactor
    rw [native_zero h]
    obtain ⟨a,b,c⟩ := markBase_jet h
    exact (stack_vertical_factors _ a b c).1
  have ax : graphVerticalAxis = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [graphVerticalAxis]
  rw [f1,one_mul] at k
  rw [articleHalfRecenteringQTranspose_zero_parameters,h.zero,add_zero,heightGraphUnitNormal_zero,ax,
    real_inner_comm]
  change 0 < σ*⟪fderiv ℝ sphereChart 0 (EuclideanSpace.single 2 1),
    markFrame (annulusNormal stackTime 0)⟫
  rw [k]
  rcases hσ with rfl | rfl <;> norm_num

end SteklovLean.Realization.Finite.InitialError
