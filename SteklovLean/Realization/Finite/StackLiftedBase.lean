module

public import SteklovLean.Realization.Finite.ArticleStackingMiddleSmooth
public import SteklovLean.Realization.Finite.InitialMiddleGraph
public import SteklovLean.Realization.Finite.VerticalSpeed

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The lifted family near the mark

The vertical lift of the midpoint field over the `4/5` annulus: at zero parameters it is the annulus,
its normal speed is `±` the field, and it is smooth.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem sign_of_sq {a : ℝ} (h : a^2 = 1) : a = 1 ∨ a = -1 := by
  have : (a-1)*(a+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with k | k
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem shift_tendsto (p0 : Plane) : Tendsto (fun q : Plane => q-p0) (𝓝 p0) (𝓝 0) := by
  have h : ContinuousAt (fun q : Plane => q-p0) p0 := by fun_prop
  have t := h.tendsto
  rwa [sub_self] at t

theorem unshift_tendsto (p0 : Plane) : Tendsto (fun q : Plane => p0+q) (𝓝 0) (𝓝 p0) := by
  have h : ContinuousAt (fun q : Plane => p0+q) 0 := by fun_prop
  have t := h.tendsto
  rwa [add_zero] at t

/-- The frame of the annulus at the mark. -/
def markFrame : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  (articleAnnulusAzimuthRotationLinearIsometryEquiv ((0:ℝ) : Real.Angle)).symm.trans
    (articleHalfRecenteringQTransposeLinearIsometryEquiv
      (articleAnnulusBoundaryChartDisplacement (4/5)) 0)


/-- The factor of the vertical height, in the parameters of the annulus. -/
def liftFactor (W : Plane → Plane) (w : Plane) : ℝ :=
  let x := nativeBoundaryHorizontal (4/5) 0 w
  stackGraphDenom (markBase W) x*stackGraphArea (markBase W) x

/-- The base point in the sphere chart. -/
def basePoint (w : Plane) : ExteriorAmbient :=
  articleVerticalProductCLM (nativeBoundaryHorizontal (4/5) 0 w,nativeBoundaryChartHeight (4/5) 0 w)

/-- The middle surface before recentring, in the parameters of the annulus. -/
def lifted {J : Type} [Fintype J] (W : Plane → Plane) (z : MiddleParam J × Plane) : ExteriorAmbient :=
  let w := z.2-(stackTime,0)
  sphereChart (basePoint w+(liftFactor W w*middleField (z.1,w)) • EuclideanSpace.single 2 1)

variable {W : Plane → Plane} {δ : ℝ} {J : Type} [Fintype J]

theorem native_smooth : ContDiffAt ℝ ∞ (nativeBoundaryHorizontal (4/5) 0) 0 ∧
    ContDiffAt ℝ ∞ (nativeBoundaryChartHeight (4/5) 0) 0 := by
  obtain ⟨ε,hε,H⟩ := nativeChart_smooth_uniform
  have K := H (4/5) (by norm_num) le_rfl 0 0 (mem_ball_self hε)
  rwa [Real.Angle.toReal_zero] at K

theorem native_zero (h : marksInverse W δ) : nativeBoundaryHorizontal (4/5) 0 0 = 0 := by
  have := (h.inverse 0 0 (mem_closedBall_self h.pos.le)).1
  rwa [h.zero] at this

theorem height_zero (h : marksInverse W δ) : nativeBoundaryChartHeight (4/5) 0 0 = 0 := by
  have := (markBase_jet h).2.1
  unfold markBase at this
  rwa [h.zero] at this

/-- `W` maps neighbourhoods of the origin onto neighbourhoods of the origin. -/
theorem marks_onto (h : marksInverse W δ) {P : Plane → Prop} (hP : ∀ᶠ x in 𝓝 (0:Plane), P (W x)) :
    ∀ᶠ w in 𝓝 (0:Plane), P w := by
  have dW := h.smooth.hasStrictFDerivAt (by simp)
  have dH : HasFDerivAt (nativeBoundaryHorizontal (4/5) 0)
      (fderiv ℝ (nativeBoundaryHorizontal (4/5) 0) 0) (W 0) := by
    rw [h.zero]
    exact (native_smooth.1.differentiableAt (by simp)).hasFDerivAt
  have e : (nativeBoundaryHorizontal (4/5) 0) ∘ W =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0:Plane) h.pos] with x hx using (h.inverse 0 x hx).1
  have c := (dH.comp (0:Plane) dW.hasFDerivAt).unique ((hasFDerivAt_id (0:Plane)).congr_of_eventuallyEq e)
  have inj : Function.Injective (fderiv ℝ W 0).toLinearMap := by
    refine Function.LeftInverse.injective (g := fderiv ℝ (nativeBoundaryHorizontal (4/5) 0) 0) fun v => ?_
    exact congrArg (fun L : Plane →L[ℝ] Plane => L v) c
  have sur := LinearMap.injective_iff_surjective.mp inj
  have m := dW.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur)
  rw [h.zero] at m
  rw [← m]
  exact hP

theorem basePoint_smooth : ContDiffAt ℝ ∞ basePoint 0 :=
  articleVerticalProductCLM.contDiff.contDiffAt.comp (0:Plane) (native_smooth.1.prodMk native_smooth.2)

theorem basePoint_zero (h : marksInverse W δ) : basePoint 0 = 0 := by
  unfold basePoint
  rw [native_zero h,height_zero h]
  exact map_zero _

theorem liftFactor_smooth (h : marksInverse W δ) : ContDiffAt ℝ ∞ (liftFactor W) 0 := by
  have k := graph_factors_smooth (markBase_jet h).1
  rw [← native_zero h] at k
  exact ContDiffAt.comp (g := fun x => stackGraphDenom (markBase W) x*stackGraphArea (markBase W) x)
    (0:Plane) k native_smooth.1

theorem chart_zero_smooth : ContDiffAt ℝ ∞ sphereChart 0 :=
  (sphereChart_contDiffAt_of_denom_ne 0 (by simp [sphereChartDenom])).of_le le_top

/-- The family is smooth at the mark. -/
theorem lifted_smooth (h : marksInverse W δ) (β : ℝ) (w ψ : J → ℝ)
    (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) (hz : β = 0 ∧ w = 0) :
    ContDiffAt ℝ ∞ (lifted (J := J) W) ((β,(w,ψ)),(stackTime,0)) := by
  let x : MiddleParam J × Plane := ((β,(w,ψ)),(stackTime,0))
  let g : MiddleParam J × Plane → Plane := fun z => z.2-(stackTime,0)
  have g0 : g x = 0 := sub_self _
  have hg : ContDiffAt ℝ ∞ g x := by unfold g; fun_prop
  have s1 : ContDiffAt ℝ ∞ (fun z => basePoint (g z)) x :=
    ContDiffAt.comp (g := basePoint) x (by rw [g0]; exact basePoint_smooth) hg
  have s2 : ContDiffAt ℝ ∞ (fun z => liftFactor W (g z)) x :=
    ContDiffAt.comp (g := liftFactor W) x (by rw [g0]; exact liftFactor_smooth h) hg
  have s3 : ContDiffAt ℝ ∞ (fun z : MiddleParam J × Plane => middleField (z.1,g z)) x :=
    ContDiffAt.comp (g := middleField (J := J)) (f := fun z : MiddleParam J × Plane => (z.1,g z)) x
      (by change ContDiffAt ℝ ∞ _ (x.1,g x); rw [g0]; exact middleField_smooth β w ψ hψ)
      (contDiffAt_fst.prodMk hg)
  have f0 : middleField (x.1,g x) = 0 := by
    simp [middleField,x,hz.1,hz.2]
  refine ContDiffAt.comp (g := sphereChart) x ?_ (s1.add ((s2.mul s3).smul contDiffAt_const))
  have v0 : basePoint (g x)+(liftFactor W (g x)*middleField (x.1,g x)) •
      (EuclideanSpace.single 2 1 : ExteriorAmbient) = 0 := by
    rw [f0,g0,basePoint_zero h,mul_zero,zero_smul,add_zero]
  change ContDiffAt ℝ ∞ sphereChart (basePoint (g x)+(liftFactor W (g x)*middleField (x.1,g x)) •
      (EuclideanSpace.single 2 1 : ExteriorAmbient))
  rw [v0]
  exact chart_zero_smooth

/-- At zero parameters the lift is the annulus. -/
theorem lifted_base (h : marksInverse W δ) : ∀ᶠ q in 𝓝 ((stackTime,0) : Plane),
    sphereChart (basePoint (q-(stackTime,0))) = markFrame (annulusPosition (4/5) q.1 q.2) := by
  have main : ∀ᶠ w in 𝓝 (0:Plane), sphereChart (basePoint w) =
      markFrame (annulusPosition (4/5) (stackTime+w.1) w.2) := by
    refine marks_onto h ?_
    filter_upwards [closedBall_mem_nhds (0:Plane) h.pos] with x hx
    have i := h.inverse 0 x hx
    have g := graph_point (c := 4/5) (θ := 0) (w := W x) (y := x) (by norm_num) (by norm_num) i.2.1 i.1 rfl
    have e : basePoint (W x) = WithLp.toLp 2 ![x.1,x.2,nativeBoundaryChartHeight (4/5) 0 (W x)] := by
      unfold basePoint
      rw [i.1]
      rfl
    rw [e,← g.2,sphereChart_rightInverse _ g.1]
    unfold framed place
    rw [add_zero,zero_add]
    rfl
  have t : Tendsto (fun q : Plane => q-(stackTime,0)) (𝓝 (stackTime,0)) (𝓝 0) := shift_tendsto _
  filter_upwards [t.eventually main] with q hq
  rw [hq]
  simp

/-- The normal speed of the vertical lift is a constant sign times the field. -/
theorem lifted_speed (h : marksInverse W δ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ᶠ q in 𝓝 ((stackTime,0) : Plane), liftFactor W (q-(stackTime,0))*
      ⟪fderiv ℝ sphereChart (basePoint (q-(stackTime,0))) (EuclideanSpace.single 2 1),
        markFrame (annulusNormal q.1 q.2)⟫ = σ := by
  let p0 : Plane := (stackTime,0)
  let G : Plane → ℝ := fun w => liftFactor W w*
    ⟪fderiv ℝ sphereChart (basePoint w) (EuclideanSpace.single 2 1),
      markFrame (annulusNormal (p0+w).1 (p0+w).2)⟫
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hc1 : (4/5:ℝ) < 1 := by norm_num
  let U : ExteriorAmbient →L[ℝ] ExteriorAmbient := markFrame.toContinuousLinearEquiv
  let P := place U 0 (4/5)
  have eP (q : Plane) : P q = markFrame (annulusPosition (4/5) q.1 q.2) := add_zero _
  have ortho (q v : Plane) : ⟪markFrame (annulusNormal q.1 q.2),fderiv ℝ P q v⟫ = 0 := by
    have sp : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
    have t : fderiv ℝ P q (1,0) = markFrame (annulusTimeVector (4/5) q.1 q.2) := place_time U 0 (4/5) q
    have a : fderiv ℝ P q (0,1) = markFrame (annulusAngleVector (4/5) q.1 q.2) := place_angle U 0 (4/5) q
    rw [sp,map_add,map_smul,map_smul,t,a,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      markFrame.inner_map_map,markFrame.inner_map_map,annulusNormal_inner_time hc hc1,
      annulusNormal_inner_angle hc hc1]
    ring
  have tr : Tendsto (fun w : Plane => p0+w) (𝓝 0) (𝓝 p0) := unshift_tendsto p0
  have base : ∀ᶠ w in 𝓝 (0:Plane), sphereChart (basePoint w) = P (p0+w) := by
    filter_upwards [tr.eventually (lifted_base h)] with w hw
    rw [eP,← hw]
    simp [p0]
  have cW : Tendsto W (𝓝 0) (𝓝 0) := by
    have := h.smooth.continuousAt.tendsto
    rwa [h.zero] at this
  have cB : Tendsto basePoint (𝓝 0) (𝓝 0) := by
    have := basePoint_smooth.continuousAt.tendsto
    rwa [basePoint_zero h] at this
  have den : ∀ᶠ w in 𝓝 (0:Plane), 0 < sphereChartDenom (basePoint w) := by
    filter_upwards [cB.eventually (ball_mem_nhds (0:ExteriorAmbient) one_pos)] with w hw
    exact sphereChartDenom_pos_of_norm_lt_one _ (mem_ball_zero_iff.mp hw)
  have sq : ∀ᶠ w in 𝓝 (0:Plane), G w^2 = 1 := by
    refine marks_onto h ?_
    filter_upwards [(eventually_eventually_nhds.mpr (cW.eventually base)),cW.eventually den,h.near,
      isOpen_ball.mem_nhds (mem_ball_self (x := (0:Plane)) h.pos)] with x hb hd hs hx
    have bx {y : Plane} (hy : y ∈ ball (0:Plane) δ) : basePoint (W y) =
        articleVerticalProductCLM (y,markBase W y) := by
      unfold basePoint markBase
      rw [(h.inverse 0 y (ball_subset_closedBall hy)).1]
    have ix := (h.inverse 0 x (ball_subset_closedBall hx)).1
    have dB : HasFDerivAt (markBase W) (fderiv ℝ (markBase W) x) x :=
      (hs.2.differentiableAt (by simp)).hasFDerivAt
    have d1 : HasFDerivAt (fun y => articleVerticalProductCLM (y,markBase W y))
        (articleVerticalProductCLM.comp ((ContinuousLinearMap.id ℝ Plane).prod (fderiv ℝ (markBase W) x))) x :=
      articleVerticalProductCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk dB)
    have hd' : 0 < sphereChartDenom (articleVerticalProductCLM (x,markBase W x)) := by rwa [← bx hx]
    have d2 := (((sphereChart_contDiffAt_of_denom_ne _ hd'.ne').differentiableAt (by simp)).hasFDerivAt.comp x
      d1)
    have d3 : HasFDerivAt (fun y => P (p0+W y)) ((fderiv ℝ P (p0+W x)).comp (fderiv ℝ W x)) x :=
      HasFDerivAt.comp (g := P) (f := fun y => p0+W y) x ((place_smooth U 0 (4/5)).differentiable (by simp) (p0+W x)).hasFDerivAt
        ((hs.1.differentiableAt (by simp)).hasFDerivAt.const_add p0)
    have eq : (sphereChart ∘ fun y => articleVerticalProductCLM (y,markBase W y)) =ᶠ[𝓝 x]
        fun y => P (p0+W y) := by
      filter_upwards [hb,isOpen_ball.mem_nhds hx] with y hy hy'
      rw [← hy,bx hy']
      rfl
    have dd := d2.unique (d3.congr_of_eventuallyEq eq)
    have vs := vertical_speed (B := markBase W) (x := x)
      (N := markFrame (annulusNormal (p0+W x).1 (p0+W x).2)) hd'
      (by rw [markFrame.inner_map_map]; exact annulusNormal_unit _ _) (fun v => by
        have e := congrArg (fun L : Plane →L[ℝ] ExteriorAmbient => L v) dd
        exact (congrArg (inner ℝ _) e).trans (ortho _ _))
    change (liftFactor W (W x)*_)^2 = 1
    unfold liftFactor
    rw [ix,bx hx]
    exact vs
  have cG : ContinuousAt G 0 := by
    have c1 : ContinuousAt (fun w => fderiv ℝ sphereChart (basePoint w)) 0 := by
      refine ContinuousAt.comp (g := fderiv ℝ sphereChart) ?_ basePoint_smooth.continuousAt
      rw [basePoint_zero h]
      exact (chart_zero_smooth.fderiv_right (m := 0) (by simp)).continuousAt
    have c2 : ContinuousAt (fun w : Plane => annulusNormal (p0+w).1 (p0+w).2) 0 := by
      refine ContinuousAt.comp (g := fun q : Plane => annulusNormal q.1 q.2) ?_ (by fun_prop)
      exact (global_phase_smooth (4/5) (p0+0)).continuousAt.snd
    exact (liftFactor_smooth h).continuousAt.mul ((c1.clm_apply continuousAt_const).inner
      (𝕜 := ℝ) (markFrame.continuous.continuousAt.comp c2))
  have s0 : G 0^2 = 1 := sq.self_of_nhds
  refine ⟨G 0,(sign_of_sq s0),?_⟩
  have near : ∀ᶠ w in 𝓝 (0:Plane), G w = G 0 := by
    filter_upwards [sq,(cG.dist (continuousAt_const (y := G 0))).eventually_lt_const
      (show dist (G 0) (G 0) < 1 by simp)] with w h1 h2
    rw [Real.dist_eq,abs_lt] at h2
    have h1' : G w^2 = 1 := h1
    rcases sign_of_sq h1' with a | a <;> rcases sign_of_sq s0 with b | b <;>
      rw [a,b] at h2 ⊢ <;> linarith [h2.1,h2.2]
  have t : Tendsto (fun q : Plane => q-p0) (𝓝 p0) (𝓝 0) := shift_tendsto p0
  filter_upwards [t.eventually near] with q hq
  rw [← hq]
  simp [G,p0]

end SteklovLean.Realization.Finite.InitialError
