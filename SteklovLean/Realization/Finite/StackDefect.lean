module

public import SteklovLean.Realization.Finite.QuadraticFamily
public import SteklovLean.Realization.Finite.StackLiftedBase
public import SteklovLean.Realization.Finite.StackLiftedFamily

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The curvature defect of the vertical lift is quadratic

The mean curvature of the vertical lift of the midpoint field vanishes to second order in the radial
coefficient and the weights, with a constant uniform in the angles of the neighbouring poles, and
the same holds for its variation along the surface.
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

variable {W : Plane → Plane} {δ : ℝ} {J : Type} [Fintype J]

/-- The mean curvature of the vertical lift. -/
def defect (W : Plane → Plane) (z : MiddleParam J × Plane) : ℝ :=
  jetTrace (jet (markFrame (annulusNormal z.2.1 z.2.2)) (fun y => lifted W (z.1,y)) z.2.1 z.2.2 1)

theorem jet_congr {f g : Plane → ExteriorAmbient} {p : Plane} (n : ExteriorAmbient) (h : f =ᶠ[𝓝 p] g)
    (hg : ContDiffAt ℝ 2 g p) : jet n f p.1 p.2 1 = jet n g p.1 p.2 1 := by
  rw [jet_eq (t := p.1) (θ := p.2) (hg.congr_of_eventuallyEq h) n 1,jet_eq (t := p.1) (θ := p.2) hg n 1]
  change linearJet n 1 (fderiv ℝ f p) (fderiv ℝ (fderiv ℝ f) p) =
    linearJet n 1 (fderiv ℝ g p) (fderiv ℝ (fderiv ℝ g) p)
  rw [h.fderiv_eq,(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

/-- The moved annulus has regular jets. -/
theorem moved_regular {p : Plane} (hl : 1/2 ≤ annulusRadius (4/5) p.1) :
    let j := jet (markFrame (annulusNormal p.1 p.2))
      (fun y => markFrame (annulusPosition (4/5) y.1 y.2)) p.1 p.2 1
    0 < detJet j ∧ AnnulusGraph.projected j ≠ 0 := by
  intro j
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hc1 : (4/5:ℝ) < 1 := by norm_num
  let U : ExteriorAmbient →L[ℝ] ExteriorAmbient := markFrame.toContinuousLinearEquiv
  let P := place U 0 (4/5)
  have eP : (fun y : Plane => markFrame (annulusPosition (4/5) y.1 y.2)) = P :=
    funext fun y => (add_zero _).symm
  have sP : ContDiffAt ℝ 2 P p := contDiffAt_infty.mp (place_smooth U 0 (4/5)).contDiffAt 2
  have t : fderiv ℝ P p (1,0) = markFrame (annulusTimeVector (4/5) p.1 p.2) := place_time U 0 (4/5) p
  have a : fderiv ℝ P p (0,1) = markFrame (annulusAngleVector (4/5) p.1 p.2) := place_angle U 0 (4/5) p
  have rad := annulusRadius_pos hc hc1 p.1
  have ej : j = linearJet (markFrame (annulusNormal p.1 p.2)) 1 (fderiv ℝ P p) (fderiv ℝ (fderiv ℝ P) p) := by
    unfold j
    rw [eP]
    exact jet_eq (t := p.1) (θ := p.2) sP _ 1
  have reg : regularJet j := by
    rw [ej]
    refine ⟨?_,?_,?_⟩
    · change ‖markFrame (annulusNormal p.1 p.2)‖ = 1
      rw [markFrame.norm_map]
      have h := annulusNormal_unit p.1 p.2
      rw [real_inner_self_eq_norm_sq] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · change ⟪markFrame (annulusNormal p.1 p.2),fderiv ℝ P p (1,0)⟫ = 0
      rw [t,markFrame.inner_map_map,annulusNormal_inner_time hc hc1]
    · change ⟪markFrame (annulusNormal p.1 p.2),fderiv ℝ P p (0,1)⟫ = 0
      rw [a,markFrame.inner_map_map,annulusNormal_inner_angle hc hc1]
  have det : 0 < detJet j := by
    rw [ej]
    change 0 < ⟪fderiv ℝ P p (1,0),fderiv ℝ P p (1,0)⟫*⟪fderiv ℝ P p (0,1),fderiv ℝ P p (0,1)⟫-
      ⟪fderiv ℝ P p (1,0),fderiv ℝ P p (0,1)⟫^2
    rw [t,a,markFrame.inner_map_map,markFrame.inner_map_map,markFrame.inner_map_map,
      annulus_time_metric hc hc1,annulus_angle_metric hc hc1,annulus_metric_orthogonal hc hc1]
    have : 0 < annulusRadius (4/5) p.1^2*annulusRadius (4/5) p.1^2 := by positivity
    linarith
  refine ⟨det,fun k => ?_⟩
  have h := congrArg norm (oriented_eq reg det)
  simp [oriented,k,reg.1] at h

theorem radius_near : ∀ᶠ q in 𝓝 ((stackTime,0) : Plane), 1/2 < annulusRadius (4/5) q.1 := by
  have c : ContinuousAt (fun q : Plane => annulusRadius (4/5) q.1) (stackTime,0) := by
    unfold annulusRadius; fun_prop
  refine c.eventually_const_lt ?_
  change (1/2:ℝ) < annulusRadius (4/5) (Real.artanh (4/5))
  rw [annulusRadius_boundary (by norm_num) (by norm_num)]
  norm_num

theorem lifted_zero (ψ : J → ℝ) (q : Plane) :
    lifted (J := J) W ((0,(0,ψ)),q) = sphereChart (basePoint (q-(stackTime,0))) := by
  simp [lifted,middleField]

theorem defect_smooth (h : marksInverse W δ) (ψ : J → ℝ) (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ContDiffAt ℝ 3 (defect (J := J) W) ((0,(0,ψ)),(stackTime,0)) := by
  let p : Plane := (stackTime,0)
  have sL := contDiffAt_infty.mp (lifted_smooth h 0 0 ψ hψ ⟨rfl,rfl⟩) 5
  have sn : ContDiffAt ℝ 3 (fun q : Plane => markFrame (annulusNormal q.1 q.2)) p :=
    markFrame.contDiff.contDiffAt.comp p (contDiffAt_infty.mp (global_phase_smooth (4/5) p).snd 3)
  have sj := jet_smooth (x := (((0,(0,ψ)),p) : MiddleParam J × Plane)) sL sn
  have e : (fun y => lifted (J := J) W ((0,(0,ψ)),y)) =ᶠ[𝓝 p]
      fun y => markFrame (annulusPosition (4/5) y.1 y.2) := by
    filter_upwards [lifted_base h] with y hy
    rw [lifted_zero,hy]
  have sP : ContDiffAt ℝ 2 (fun y : Plane => markFrame (annulusPosition (4/5) y.1 y.2)) p :=
    markFrame.contDiff.contDiffAt.comp p
      (contDiffAt_infty.mp (global_phase_smooth (4/5) p).fst 2)
  obtain ⟨d,pr⟩ := moved_regular (p := p) radius_near.self_of_nhds.le
  rw [← jet_congr _ e sP] at d pr
  exact (trace_smooth_three d pr).comp ((0,(0,ψ)),p) sj

/-- The first variation of the vertical lift vanishes, uniformly in the angles. -/
theorem defect_stationary (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : J → ℝ, (∀ j, ψ j ∈ Icc l u) → ∀ p : Plane, p ∈ ball ((stackTime,0) : Plane) ε →
      stackTime < p.1 → ∀ (β : ℝ) (w : J → ℝ), defect (J := J) W ((0,(0,ψ)),p) = 0 ∧
        HasDerivAt (fun s : ℝ => defect (J := J) W ((s*β,(s • w,ψ)),p)) 0 0 := by
  let p0 : Plane := (stackTime,0)
  let K : Set (MiddleParam J × Plane) :=
    (fun ψ : J → ℝ => ((0,(0,ψ)),p0)) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  have sub : K ⊆ interior {z | ContDiffAt ℝ 4 (lifted (J := J) W) z} := by
    rintro _ ⟨ψ,hψ,rfl⟩
    refine mem_interior_iff_mem_nhds.mpr ?_
    exact (contDiffAt_infty.mp (lifted_smooth h 0 0 ψ (fun j =>
      ⟨hl.trans_le (hψ j (mem_univ j)).1,(hψ j (mem_univ j)).2.trans_lt hu⟩) ⟨rfl,rfl⟩) 4).eventually (by simp)
  obtain ⟨ε₁,h₁,H⟩ := hK.exists_thickening_subset_open isOpen_interior sub
  obtain ⟨σ,_,speed⟩ := lifted_speed h
  have den : ∀ᶠ q in 𝓝 p0, 0 < sphereChartDenom (basePoint (q-p0)) := by
    have cB : Tendsto basePoint (𝓝 0) (𝓝 0) := by
      have := basePoint_smooth.continuousAt.tendsto
      rwa [basePoint_zero h] at this
    filter_upwards [(cB.comp (shift_tendsto p0)).eventually (ball_mem_nhds (0:ExteriorAmbient) one_pos)]
      with w hw
    exact sphereChartDenom_pos_of_norm_lt_one _ (mem_ball_zero_iff.mp hw)
  obtain ⟨ε₂,h₂,E⟩ := Metric.eventually_nhds_iff_ball.mp
    ((lifted_base h).and (speed.and (den.and radius_near)))
  refine ⟨min ε₁ ε₂,lt_min h₁ h₂,?_⟩
  intro ψ hψ p hp hpt β w
  have smooth (q : Plane) (hq : q ∈ ball p0 (min ε₁ ε₂)) :
      ContDiffAt ℝ 4 (lifted (J := J) W) ((0,(0,ψ)),q) := by
    refine interior_subset (s := {z | ContDiffAt ℝ 4 (lifted (J := J) W) z}) (H (mem_thickening_iff.mpr
      ⟨((0,(0,ψ)),p0),⟨ψ,fun j _ => hψ j,rfl⟩,?_⟩))
    rw [Prod.dist_eq]
    simp only [dist_self]
    exact max_lt h₁ (hq.trans_le (min_le_left _ _))
  have near : ball p0 (min ε₁ ε₂) ∈ 𝓝 p := isOpen_ball.mem_nhds hp
  let Y : ℝ × Plane → ExteriorAmbient := fun x => lifted (J := J) W ((x.1*β,(x.1 • w,ψ)),x.2)
  have sY (q : Plane) (hq : q ∈ ball p0 (min ε₁ ε₂)) : ContDiffAt ℝ 4 Y (0,q) := by
    refine ContDiffAt.comp (g := lifted (J := J) W)
      (f := fun x : ℝ × Plane => (((x.1*β,(x.1 • w,ψ)),x.2) : MiddleParam J × Plane)) (0,q) ?_ (by fun_prop)
    change ContDiffAt ℝ 4 _ ((0*β,((0:ℝ) • w,ψ)),q)
    rw [zero_mul,zero_smul]
    exact smooth q hq
  have lin (s : ℝ) (y : Plane) : middleField ((s*β,(s • w,ψ)),y) = s*middleField ((β,(w,ψ)),y) := by
    simp only [middleField,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have vel (q : Plane) (hq : q ∈ ball p0 (min ε₁ ε₂)) :
      ⟪fderiv ℝ Y (0,q) (1,0),markFrame (annulusNormal q.1 q.2)⟫ = σ*middleField ((β,(w,ψ)),q-p0) := by
    obtain ⟨_,sp,dn,_⟩ := E q (ball_subset_ball (min_le_right _ _) hq)
    have l1 : HasDerivAt (fun s : ℝ => ((s,q) : ℝ × Plane)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have a : HasDerivAt (fun s : ℝ => Y (s,q)) (fderiv ℝ Y (0,q) (1,0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := Y) (f := fun s : ℝ => ((s,q) : ℝ × Plane)) (0:ℝ)
        ((sY q hq).differentiableAt (by simp)).hasFDerivAt l1
    let m := liftFactor W (q-p0)*middleField ((β,(w,ψ)),q-p0)
    have b : HasDerivAt (fun s : ℝ => basePoint (q-p0)+(s*m) • (EuclideanSpace.single 2 1 : ExteriorAmbient))
        (m • EuclideanSpace.single 2 1) 0 := by
      have := (((hasDerivAt_id' (0:ℝ)).mul_const m).smul_const
        (EuclideanSpace.single 2 1 : ExteriorAmbient)).const_add (basePoint (q-p0))
      rwa [one_mul] at this
    have c : HasDerivAt (fun s : ℝ => sphereChart (basePoint (q-p0)+(s*m) •
        (EuclideanSpace.single 2 1 : ExteriorAmbient)))
        (fderiv ℝ sphereChart (basePoint (q-p0)) (m • EuclideanSpace.single 2 1)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := sphereChart) (f := fun s : ℝ => basePoint (q-p0)+(s*m) •
        (EuclideanSpace.single 2 1 : ExteriorAmbient)) (0:ℝ) ?_ b
      rw [zero_mul,zero_smul,add_zero]
      exact ((sphereChart_contDiffAt_of_denom_ne _ dn.ne').differentiableAt (by simp)).hasFDerivAt
    have e : (fun s : ℝ => Y (s,q)) = fun s : ℝ => sphereChart (basePoint (q-p0)+(s*m) •
        (EuclideanSpace.single 2 1 : ExteriorAmbient)) := by
      funext s
      change sphereChart (basePoint (q-p0)+(liftFactor W (q-p0)*middleField ((s*β,(s • w,ψ)),q-p0)) • _) = _
      rw [lin,show liftFactor W (q-p0)*(s*middleField ((β,(w,ψ)),q-p0)) = s*m by unfold m; ring]
    rw [e] at a
    rw [a.unique c,map_smul,real_inner_smul_left,← sp]
    unfold m
    ring
  obtain ⟨_,_,_,rad⟩ := E p (ball_subset_ball (min_le_right _ _) hp)
  have y0 (y : Plane) : Y (0,y) = sphereChart (basePoint (y-p0)) := by
    change lifted W ((0*β,((0:ℝ) • w,ψ)),y) = _
    rw [zero_mul,zero_smul,lifted_zero]
  have key := first_variation_frame (c := 4/5) (by norm_num) (by norm_num) markFrame rad.le (sY p hp)
    (by
      filter_upwards [near] with y hy
      rw [y0]
      exact (E y (ball_subset_ball (min_le_right _ _) hy)).1) (by
      intro v
      obtain ⟨_,jac⟩ := middleField_jacobi β w ψ hpt
      let f : Plane → ℝ := fun y => middleField ((β,(w,ψ)),y-p0)
      have ev : v =ᶠ[𝓝 p] fun y => σ*f y := by
        filter_upwards [near] with y hy using vel y hy
      have e1 : (fun t => v (t,p.2)) =ᶠ[𝓝 p.1] fun t => σ*f (t,p.2) :=
        (show ContinuousAt (fun t : ℝ => ((t,p.2) : Plane)) p.1 by fun_prop).eventually ev
      have e2 : (fun t => v (p.1,t)) =ᶠ[𝓝 p.2] fun t => σ*f (p.1,t) :=
        (show ContinuousAt (fun t : ℝ => ((p.1,t) : Plane)) p.2 by fun_prop).eventually ev
      have dd (g : ℝ → ℝ) (t : ℝ) : deriv (deriv fun t => σ*g t) t = σ*deriv (deriv g) t := by
        have : (deriv fun t => σ*g t) = fun t => σ*deriv g t := funext fun t => deriv_const_mul_field σ
        rw [this,deriv_const_mul_field]
      have ep : v p = σ*f p := ev.self_of_nhds
      rw [e1.deriv.deriv_eq,e2.deriv.deriv_eq,ep,dd,dd]
      change deriv (deriv fun t => f (t,p.2)) p.1+deriv (deriv fun θ => f (p.1,θ)) p.2+
        2*f p*(Real.cosh p.1)⁻¹^2 = 0 at jac
      linear_combination σ*jac)
  refine ⟨?_,key.2⟩
  have k := key.1
  have e : (fun y => Y (0,y)) = fun y => lifted (J := J) W ((0,(0,ψ)),y) := by
    funext y
    rw [y0,lifted_zero]
  rw [e] at k
  exact k

theorem norm_zero_pair (x : Plane) : ‖(((0,(0,0)),x) : MiddleParam J × Plane)‖ = ‖x‖ := by
  have z : ((0,(0,0)) : MiddleParam J) = 0 := rfl
  rw [z,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]

/-- The quadratic bound off the rim, with continuity up to the rim. -/
theorem defect_bound_open (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (β : ℝ) (w ψ : J → ℝ), |β| < ε → ‖w‖ < ε → (∀ j, ψ j ∈ Icc l u) →
      (∀ p ∈ ball ((stackTime,0) : Plane) ε,
        ContinuousAt (fun q => defect W ((β,(w,ψ)),q)) p) ∧
      ∀ p ∈ ball ((stackTime,0) : Plane) ε, stackTime < p.1 →
        |defect W ((β,(w,ψ)),p)| ≤ C*(max |β| ‖w‖)^2 ∧
        ∀ q ∈ ball ((stackTime,0) : Plane) ε, stackTime < q.1 →
          |defect W ((β,(w,ψ)),p)-defect W ((β,(w,ψ)),q)| ≤ C*(max |β| ‖w‖)^2*dist p q := by
  let p0 : Plane := (stackTime,0)
  let K : Set (MiddleParam J × Plane) :=
    (fun ψ : J → ℝ => ((0,(0,ψ)),p0)) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  have sm : ∀ x ∈ K, ContDiffAt ℝ 3 (defect (J := J) W) x := by
    rintro _ ⟨ψ,hψ,rfl⟩
    exact defect_smooth h ψ fun j =>
      ⟨hl.trans_le (hψ j (mem_univ j)).1,(hψ j (mem_univ j)).2.trans_lt hu⟩
  obtain ⟨ε₁,C,h₁,hC,Q⟩ := quadratic_family hK sm
  obtain ⟨ε₂,M,h₂,_,D⟩ := uniform_jets hK sm
  obtain ⟨ε₃,h₃,S⟩ := defect_stationary (J := J) h hl hu
  have h₂' : 0 < ε₂/2 := half_pos h₂
  refine ⟨min ε₁ (min (ε₂/2) ε₃),C,lt_min h₁ (lt_min h₂' h₃),hC,?_⟩
  intro β w ψ hβ hw hψ
  let κ : MiddleParam J × Plane := ((0,(0,ψ)),p0)
  have hκ : κ ∈ K := ⟨ψ,fun j _ => hψ j,rfl⟩
  let v : MiddleParam J × Plane := ((β,(w,0)),0)
  have nv : ‖v‖ = max |β| ‖w‖ := by
    simp only [v,Prod.norm_def,norm_zero,Real.norm_eq_abs]
    rw [max_eq_left (norm_nonneg w),max_eq_left ((abs_nonneg β).trans (le_max_left _ _))]
  let b (q : Plane) : MiddleParam J × Plane := ((0,(0,0)),q-p0)
  have nb (q : Plane) : ‖b q‖ = dist q p0 := by
    rw [dist_eq_norm]
    exact norm_zero_pair _
  have e0 (q : Plane) : κ+b q = ((0,(0,ψ)),q) := by simp [κ,b]
  have e1 (q : Plane) : κ+b q+v = ((β,(w,ψ)),q) := by rw [e0]; simp [v]
  have data (q : Plane) (hq : q ∈ ball p0 (min ε₁ (min (ε₂/2) ε₃))) (hqt : stackTime < q.1) :
      ‖b q‖ < ε₁ ∧ defect W (κ+b q) = 0 ∧ fderiv ℝ (defect W) (κ+b q) v = 0 := by
    have q1 : dist q p0 < ε₁ := hq.trans_le (min_le_left _ _)
    have q2 : dist q p0 < ε₂ := (hq.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (half_lt_self h₂)
    have q3 : dist q p0 < ε₃ := hq.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨z1,z2⟩ := S ψ hψ q q3 hqt β w
    refine ⟨by rwa [nb],by rwa [e0],?_⟩
    have d := (D κ hκ (κ+b q) (by rw [mem_ball,dist_eq_norm,add_sub_cancel_left,nb]; exact q2)).1
    have line : HasDerivAt (fun s : ℝ => κ+b q+s • v) v 0 := by
      have := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (κ+b q)
      rwa [one_smul] at this
    have c : HasDerivAt (fun s : ℝ => defect W (κ+b q+s • v)) (fderiv ℝ (defect W) (κ+b q) v) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := defect (J := J) W) (f := fun s : ℝ => κ+b q+s • v)
        (0:ℝ) ?_ line
      rw [zero_smul,add_zero]
      exact (d.differentiableAt (by simp)).hasFDerivAt
    have e : (fun s : ℝ => defect W (κ+b q+s • v)) = fun s : ℝ => defect W ((s*β,(s • w,ψ)),q) := by
      funext s
      rw [e0]
      simp [v]
    rw [e] at c
    exact c.unique z2
  have hv : ‖v‖ < ε₁ := by
    rw [nv]
    exact max_lt (hβ.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
  have hv2 : ‖v‖ < ε₂/2 := by
    rw [nv]
    exact max_lt (hβ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨fun p hp => ?_,?_⟩
  · have q2 : dist p p0 < ε₂/2 := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have d := (D κ hκ (κ+b p+v) (by
      rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
      have := norm_add_le (b p) v
      rw [nb] at this
      linarith)).1
    rw [e1] at d
    exact ContinuousAt.comp (g := defect W) (f := fun q : Plane => (((β,(w,ψ)),q) : MiddleParam J × Plane))
      d.continuousAt (by fun_prop)
  intro p hp hpt
  obtain ⟨p1,p2,p3⟩ := data p hp hpt
  obtain ⟨k1,k2⟩ := Q κ hκ (b p) v p1 hv p2 p3
  rw [e1,nv] at k1
  refine ⟨k1,fun q hq hqt => ?_⟩
  obtain ⟨q1,q2,q3⟩ := data q hq hqt
  have k := k2 (b q) q1 q2 q3
  rw [e1,e1,nv] at k
  have : ‖b p-b q‖ = dist p q := by
    have : b p-b q = ((0,(0,0)),p-q) := by
      refine Prod.ext ?_ ?_
      · change ((0,(0,0)) : MiddleParam J)-(0,(0,0)) = (0,(0,0))
        exact sub_self _
      · change p-p0-(q-p0) = p-q
        abel
    rw [this,dist_eq_norm]
    exact norm_zero_pair _
  rwa [this] at k

/-- **Quadratic defect**, up to the rim. -/
theorem defect_bound (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (β : ℝ) (w ψ : J → ℝ), |β| < ε → ‖w‖ < ε → (∀ j, ψ j ∈ Icc l u) →
      ∀ p ∈ ball ((stackTime,0) : Plane) ε, stackTime ≤ p.1 →
        |defect W ((β,(w,ψ)),p)| ≤ C*(max |β| ‖w‖)^2 ∧
        ∀ q ∈ ball ((stackTime,0) : Plane) ε, stackTime ≤ q.1 →
          |defect W ((β,(w,ψ)),p)-defect W ((β,(w,ψ)),q)| ≤ C*(max |β| ‖w‖)^2*dist p q := by
  obtain ⟨ε,C,hε,hC,H⟩ := defect_bound_open (J := J) h hl hu
  refine ⟨ε,C,hε,hC,?_⟩
  intro β w ψ hβ hw hψ
  obtain ⟨cont,main⟩ := H β w ψ hβ hw hψ
  let D : Plane → ℝ := fun q => defect W ((β,(w,ψ)),q)
  have shift (p : Plane) : Tendsto (fun s : ℝ => p+(s,0)) (𝓝[>] 0) (𝓝 p) := by
    have c : ContinuousAt (fun s : ℝ => p+((s,0) : Plane)) 0 := by fun_prop
    have t := c.tendsto
    rw [show p+((0:ℝ),(0:ℝ)) = p from add_zero p] at t
    exact t.mono_left nhdsWithin_le_nhds
  have good (p : Plane) (hp : p ∈ ball ((stackTime,0) : Plane) ε) (hpt : stackTime ≤ p.1) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, p+(s,0) ∈ ball ((stackTime,0) : Plane) ε ∧ stackTime < (p+(s,0)).1 := by
    filter_upwards [(shift p).eventually (isOpen_ball.mem_nhds hp),self_mem_nhdsWithin] with s h1 h2
    refine ⟨h1,?_⟩
    have : 0 < s := h2
    change stackTime < p.1+s
    linarith
  intro p hp hpt
  have tp : Tendsto (fun s : ℝ => D (p+(s,0))) (𝓝[>] 0) (𝓝 (D p)) := (cont p hp).tendsto.comp (shift p)
  constructor
  · refine le_of_tendsto tp.abs ?_
    filter_upwards [good p hp hpt] with s hs using (main _ hs.1 hs.2).1
  intro q hq hqt
  have tq : Tendsto (fun s : ℝ => D (q+(s,0))) (𝓝[>] 0) (𝓝 (D q)) := (cont q hq).tendsto.comp (shift q)
  refine le_of_tendsto (tp.sub tq).abs ?_
  filter_upwards [good p hp hpt,good q hq hqt] with s hs hs'
  have k := (main _ hs.1 hs.2).2 _ hs'.1 hs'.2
  rwa [dist_add_right] at k

end SteklovLean.Realization.Finite.InitialError
