module

public import SteklovLean.Realization.Finite.StackMiddleCurvature

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The curvature defect of the recentred middle graph

The bound of `defect_bound`, read on the recentred graph over the physical half disk.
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

variable {W : Plane → Plane} {δ : ℝ} {J : Type} [Fintype J]

/-- Horizontal part of the middle surface in a fixed frame. -/
def horizontal (W : Plane → Plane) (f : MiddleFrame J) (x : Plane) : Plane := (middleSurface W (f,x)).1

theorem horizontal_deriv {η : ℝ} {V : Set Plane} {f : MiddleFrame J} {x : Plane}
    (g : GoodPoint W δ η V (f,x)) : ContDiffAt ℝ ∞ (horizontal W f) x ∧
      ‖fderiv ℝ (horizontal W f) x-ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2 ∧
      Function.Injective (fderiv ℝ (horizontal W f) x).toLinearMap := by
  have sl : HasFDerivAt (fun y : Plane => ((f,y) : MiddleFrame J × Plane))
      (ContinuousLinearMap.inr ℝ (MiddleFrame J) Plane) x :=
    (hasFDerivAt_const f x).prodMk (hasFDerivAt_id x)
  have d : HasFDerivAt (horizontal W f) _ x := (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp x
    ((g.smooth.differentiableAt (by simp)).hasFDerivAt.comp x sl)
  have n : ‖fderiv ℝ (horizontal W f) x-ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2 := by
    rw [d.fderiv]
    exact g.slope
  refine ⟨(ContDiffAt.comp (g := middleSurface W) (f := fun y : Plane => ((f,y) : MiddleFrame J × Plane))
    x g.smooth (by fun_prop)).fst,n,?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e := (fderiv ℝ (horizontal W f) x-ContinuousLinearMap.id ℝ Plane).le_of_opNorm_le n v
  have hv' : fderiv ℝ (horizontal W f) x v = 0 := hv
  rw [sub_apply,hv',zero_sub,norm_neg] at e
  change ‖v‖ ≤ 1/2*‖v‖ at e
  exact norm_le_zero_iff.mp (by linarith)

theorem horizontal_expand {η r : ℝ} {V : Set Plane} {f : MiddleFrame J}
    (g : ∀ x ∈ ball (0:Plane) r, GoodPoint W δ η V (f,x)) {x y : Plane} (hx : x ∈ ball (0:Plane) r)
    (hy : y ∈ ball (0:Plane) r) : ‖x-y‖ ≤ 2*‖horizontal W f x-horizontal W f y‖ := by
  have m := (convex_ball (0:Plane) r).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := horizontal W f)
    (φ := ContinuousLinearMap.id ℝ Plane) (C := 1/2)
    (fun z hz => (horizontal_deriv (g z hz)).1.differentiableAt (by simp))
    (fun z hz => (horizontal_deriv (g z hz)).2.1) hy hx
  change ‖horizontal W f x-horizontal W f y-(x-y)‖ ≤ 1/2*‖x-y‖ at m
  have t := norm_sub_norm_le (x-y) (horizontal W f x-horizontal W f y)
  rw [norm_sub_rev] at m
  linarith

/-- The recentred point, in the sphere. -/
theorem recentred_point (h : marksInverse W δ) {η : ℝ} {V : Set Plane} {b p B : ℝ} {ζ : MiddleParam J}
    {x y : Plane} (g : GoodPoint W δ η V (((b,p),ζ),x))
    (e : middleSurface W (((b,p),ζ),x) = (y,B)) :
    sphereChart (articleVerticalProductCLM (y,B)) =
      articleHalfRecenteringQTranspose b p (lifted W (ζ,(stackTime,0)+W x)) := by
  let M := articleHalfRecenteringMap b p (liftPoint W ζ x)
  have e' : ((M.ofLp 0,M.ofLp 1),M.ofLp 2) = (y,B) := e
  have pt : articleVerticalProductCLM (y,B) = M := by
    rw [← e']
    ext k
    fin_cases k <;> simp [articleVerticalProductCLM]
  rw [pt,lifted_eq h ζ g.mem]
  exact sphereChart_rightInverse _ g.axis

/-- The recentring preserves the side of the boundary plane. -/
theorem recentred_side (h : marksInverse W δ) {η : ℝ} {V : Set Plane} {b p B : ℝ} {ζ : MiddleParam J}
    {x y : Plane} (g : GoodPoint W δ η V (((b,p),ζ),x))
    (e : middleSurface W (((b,p),ζ),x) = (y,B)) (hy : 0 ≤ y.1)
    (hd : 0 < sphereChartDenom (articleVerticalProductCLM (y,B))) : stackTime ≤ ((stackTime,0)+W x).1 := by
  have k := recentred_point h g e
  rw [lifted_eq h ζ g.mem] at k
  have n := congrArg (fun X => ‖X‖^2-1) k
  dsimp only at n
  rw [articleHalfRecenteringQTranspose_norm,sphereChart_norm_sq_sub_one _ hd.ne',
    sphereChart_norm_sq_sub_one _ g.denom.ne'] at n
  have y0 : (articleVerticalProductCLM (y,B)).ofLp 0 = y.1 := by simp [articleVerticalProductCLM]
  have x0 : (liftPoint W ζ x).ofLp 0 = x.1 := by
    simp [liftPoint,articleVerticalGraphLift,articleVerticalProductCLM]
  rw [y0,x0] at n
  have pos : 0 ≤ 2*x.1/sphereChartDenom (liftPoint W ζ x) := by rw [← n]; positivity
  have hx : 0 ≤ x.1 := by
    have := mul_nonneg pos g.denom.le
    rw [div_mul_cancel₀ _ g.denom.ne'] at this
    linarith
  have := (h.inverse 0 x (ball_subset_closedBall g.mem)).2.2.1.mpr hx
  change stackTime ≤ stackTime+(W x).1
  linarith

theorem jetTrace_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (n : ExteriorAmbient) (X : Plane → ExteriorAmbient)
    (p : Plane) : jetTrace (jet (σ • n) X p.1 p.2 1) = σ*jetTrace (jet n X p.1 p.2 1) := by
  rcases hσ with rfl | rfl
  · rw [one_smul,one_mul]
  · rw [neg_one_smul,neg_one_mul]
    exact jetTrace_neg n _ _ _ _ _

/-- The curvature of the recentred graph is the defect of the lift, up to sign. -/
theorem recentred_curvature (h : marksInverse W δ) {η r r' σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {V : Set Plane}
    {b p : ℝ} {ζ : MiddleParam J} {B : Plane → ℝ} {X : Plane → Plane}
    (g : ∀ x ∈ ball (0:Plane) r, GoodPoint W δ η V (((b,p),ζ),x))
    (gr : ∀ y ∈ ball (0:Plane) r', X y ∈ ball (0:Plane) r ∧
      middleSurface W (((b,p),ζ),X y) = (y,B y))
    (sB : ∀ y ∈ ball (0:Plane) r', ContDiffAt ℝ ∞ B y) {z : ℂ} (hz : (z.re,z.im) ∈ ball (0:Plane) r')
    (hd : 0 < sphereChartDenom (articleVerticalProductCLM ((z.re,z.im),B (z.re,z.im))))
    (sign : 0 < σ*⟪articleHalfRecenteringQTranspose b p
        (markFrame (annulusNormal ((stackTime,0)+W (X (z.re,z.im))).1 ((stackTime,0)+W (X (z.re,z.im))).2)),
        fderiv ℝ sphereChart (articleVerticalProductCLM ((z.re,z.im),B (z.re,z.im)))
          (heightGraphUnitNormal (fderiv ℝ (pull B) z))⟫) :
    BridgeTail.graphCurv true (pull B) z = σ*defect W (ζ,(stackTime,0)+W (X (z.re,z.im))) := by
  let j : ℂ → Plane := fun z => (z.re,z.im)
  have hj : ContDiff ℝ ∞ j := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
  let p0 : Plane := (stackTime,0)
  let x := X (j z)
  have near : ball (0:Plane) r' ∈ 𝓝 (j z) := isOpen_ball.mem_nhds hz
  have hor {y : Plane} (hy : y ∈ ball (0:Plane) r') : horizontal W ((b,p),ζ) (X y) = y :=
    congrArg Prod.fst (gr y hy).2
  have cX : ContinuousAt X (j z) := by
    have l : LipschitzOnWith 2 X (ball (0:Plane) r') := LipschitzOnWith.of_dist_le_mul fun a ha a' ha' => by
      have k := horizontal_expand g (gr a ha).1 (gr a' ha').1
      rw [hor ha,hor ha'] at k
      simpa [dist_eq_norm] using k
    exact (l.continuousOn).continuousAt near
  have G := g x (gr _ hz).1
  obtain ⟨s1,_,inj⟩ := horizontal_deriv G
  have sX : ContDiffAt ℝ ∞ X (j z) := right_inverse_smooth_of_continuous s1 inj cX
    (by filter_upwards [near] with y hy using hor hy)
  have sq : ContDiffAt ℝ ∞ (fun c => p0+W (X (j c))) z := by
    have a : ContDiffAt ℝ ∞ (fun c => X (j c)) z := ContDiffAt.comp (g := X) (f := j) z sX hj.contDiffAt
    exact contDiffAt_const.add (ContDiffAt.comp (g := W) (f := fun c => X (j c)) z G.marks a)
  have sf : ContDiffAt ℝ ∞ (pull B) z := ContDiffAt.comp (g := B) (f := j) z (sB _ hz) hj.contDiffAt
  have pt (c : ℂ) : horizontalEndGraphPoint (pull B) c = articleVerticalProductCLM (j c,B (j c)) := by
    ext k
    fin_cases k <;> simp [horizontalEndGraphPoint,articleVerticalProductCLM,pull,j]
  let Q := articleHalfRecenteringQTransposeLinearIsometry b p
  let P : Plane → ExteriorAmbient := fun q => Q (lifted W (ζ,q))
  have sP : ContDiffAt ℝ 2 (fun q => lifted W (ζ,q)) (p0+W x) :=
    ContDiffAt.comp (g := lifted W) (f := fun q : Plane => ((ζ,q) : MiddleParam J × Plane)) (p0+W x)
      G.lift (by fun_prop)
  let m := markFrame (annulusNormal (p0+W x).1 (p0+W x).2)
  obtain ⟨i1,i2⟩ := jet_isometry Q sP m
  have main := graph_trace_sphere (P := P) (f := pull B) (q := fun c => p0+W (X (j c))) (z := z)
    (n := σ • Q m) (sf.of_le (by simp))
    (Q.toContinuousLinearMap.contDiff.contDiffAt.comp (p0+W x) sP) (sq.of_le (by simp))
    (by rw [pt]; exact hd) (by
      have near' : j ⁻¹' ball (0:Plane) r' ∈ 𝓝 z := hj.continuous.continuousAt.preimage_mem_nhds near
      filter_upwards [near'] with c hc
      change sphereChart (horizontalEndGraphPoint (pull B) c) = _
      rw [pt]
      exact recentred_point h (g _ (gr _ hc).1) (gr _ hc).2) (by
      have d := G.det
      change 0 < detJet (jet (Q m) (fun q => Q (lifted W (ζ,q))) (p0+W x).1 (p0+W x).2 1)
      rw [i2]
      exact d) (by
      rw [pt,real_inner_smul_left]
      exact sign)
  change articleSphereChartGraphEuclideanTrace (pull B) z = _
  rw [main,jetTrace_sign hσ]
  congr 1

/-- **Curvature of the recentred middle graph.** -/
theorem middle_curvature (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ), |b| < ε → |p| < ε → |β| < ε → ‖w‖ < ε →
      (∀ j, ψ j ∈ Icc l u) → ∀ (B : Plane → ℝ) (X : Plane → Plane) (r : ℝ),
      (∀ y ∈ ball (0:Plane) r, ‖X y‖ < ε ∧ middleSurface W (((b,p),(β,(w,ψ))),X y) = (y,B y)) →
      (∀ y ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ B y ∧ ‖y‖ < ε ∧ |B y| < ε ∧ ‖fderiv ℝ B y‖ < ε) →
      ∀ z : ℂ, (z.re,z.im) ∈ ball (0:Plane) r → 0 ≤ z.re →
        |BridgeTail.graphCurv true (pull B) z| ≤ C*(max |β| ‖w‖)^2 ∧
        ∀ z' : ℂ, (z'.re,z'.im) ∈ ball (0:Plane) r → 0 ≤ z'.re →
          |BridgeTail.graphCurv true (pull B) z-BridgeTail.graphCurv true (pull B) z'| ≤
            C*(max |β| ‖w‖)^2*dist z z' := by
  obtain ⟨ε₁,C,h₁,hC,D⟩ := defect_bound (J := J) h hl hu
  obtain ⟨σ,hσ,sg⟩ := sign_near h
  obtain ⟨ε₂,h₂,Sg⟩ := Metric.eventually_nhds_iff.mp sg
  obtain ⟨M,V,hV,lip⟩ := (h.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  let K : Set (MiddleFrame J × Plane) :=
    (fun ψ : J → ℝ => (((0,0),(0,(0,ψ))),0)) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  obtain ⟨ε₃,h₃,G⟩ := uniform_near hK (P := GoodPoint W δ ε₁ V) (by
    rintro _ ⟨ψ,hψ,rfl⟩
    exact good_near h h₁ hV ψ fun j =>
      ⟨hl.trans_le (hψ j (mem_univ j)).1,(hψ j (mem_univ j)).2.trans_lt hu⟩)
  let L : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  let k := ‖articleVerticalProductCLM‖+‖L‖+1
  have k1 : 1 ≤ k := by unfold k; linarith [norm_nonneg articleVerticalProductCLM,norm_nonneg L]
  have k0 : 0 < k := by linarith
  let ε := min (min ε₁ ε₃) (min (1/2) (ε₂/k))
  have hε : 0 < ε := by unfold ε; positivity
  have e1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e3 : ε ≤ ε₃ := (min_le_left _ _).trans (min_le_right _ _)
  have e4 : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have e5 : ε ≤ ε₂/k := (min_le_right _ _).trans (min_le_right _ _)
  have e5' : k*ε ≤ ε₂ := by rwa [le_div_iff₀ k0,mul_comm] at e5
  have e2 : ε ≤ ε₂ := by nlinarith
  refine ⟨ε,C*(2*M+1),hε,by positivity,?_⟩
  intro b p β w ψ hb hp hβ hw hψ B X r gr sB
  have good (x : Plane) (hx : x ∈ ball (0:Plane) ε) : GoodPoint W δ ε₁ V (((b,p),(β,(w,ψ))),x) := by
    refine G _ ⟨ψ,fun j _ => hψ j,rfl⟩ _ ?_
    refine lt_of_lt_of_le ?_ e3
    rw [mem_ball_zero_iff] at hx
    simp only [Prod.dist_eq,dist_zero_right,dist_self,Real.norm_eq_abs]
    exact max_lt (max_lt (max_lt hb hp) (max_lt hβ (max_lt hw hε))) (by
      simpa [Prod.norm_def] using hx)
  have gr' (y : Plane) (hy : y ∈ ball (0:Plane) r) : X y ∈ ball (0:Plane) ε ∧
      middleSurface W (((b,p),(β,(w,ψ))),X y) = (y,B y) :=
    ⟨mem_ball_zero_iff.mpr (gr y hy).1,(gr y hy).2⟩
  have den (y : Plane) (hy : y ∈ ball (0:Plane) r) :
      0 < sphereChartDenom (articleVerticalProductCLM (y,B y)) := by
    have y0 : (articleVerticalProductCLM (y,B y)).ofLp 0 = y.1 := by simp [articleVerticalProductCLM]
    unfold sphereChartDenom
    rw [y0]
    have a : |y.1| ≤ ‖y‖ := norm_fst_le y
    have := (sB y hy).2.1
    have := le_abs_self y.1
    linarith [sq_nonneg ‖articleVerticalProductCLM (y,B y)‖]
  have curv (z : ℂ) (hz : (z.re,z.im) ∈ ball (0:Plane) r) : BridgeTail.graphCurv true (pull B) z =
      σ*defect W ((β,(w,ψ)),(stackTime,0)+W (X (z.re,z.im))) := by
    obtain ⟨s,n1,n2,n3⟩ := sB _ hz
    refine recentred_curvature h hσ good gr' (fun y hy => (sB y hy).1) hz (den _ hz) ?_
    have d : fderiv ℝ (pull B) z = (fderiv ℝ B (z.re,z.im)).comp L :=
      ((s.differentiableAt (by simp)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
    refine Sg (y := (((b,p),X (z.re,z.im)),(articleVerticalProductCLM ((z.re,z.im),B (z.re,z.im)),
      fderiv ℝ (pull B) z))) ?_
    have a1 : ‖articleVerticalProductCLM ((z.re,z.im),B (z.re,z.im))‖ < ε₂ := by
      refine (articleVerticalProductCLM.le_opNorm _).trans_lt (lt_of_lt_of_le ?_ e5')
      have n : ‖(((z.re,z.im),B (z.re,z.im)) : Plane × ℝ)‖ < ε := max_lt n1 n2
      have : ‖articleVerticalProductCLM‖ < k := by unfold k; linarith [norm_nonneg L]
      exact mul_lt_mul'' this n (norm_nonneg _) (norm_nonneg _)
    have a2 : ‖fderiv ℝ (pull B) z‖ < ε₂ := by
      rw [d]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (lt_of_lt_of_le ?_ e5')
      have : ‖L‖ < k := by unfold k; linarith [norm_nonneg articleVerticalProductCLM]
      rw [mul_comm]
      exact mul_lt_mul'' this n3 (norm_nonneg _) (norm_nonneg _)
    have a3 : ‖X (z.re,z.im)‖ < ε₂ := (gr _ hz).1.trans_le e2
    have a0 : ‖((b,p) : Plane)‖ < ε₂ := (max_lt hb hp).trans_le e2
    have z0 : (((0,0),(0,0)) : (Plane × Plane) × (ExteriorAmbient × (ℂ →L[ℝ] ℝ))) = 0 := rfl
    rw [z0,dist_zero_right]
    exact max_lt (max_lt a0 a3) (max_lt a1 a2)
  have side (z : ℂ) (hz : (z.re,z.im) ∈ ball (0:Plane) r) (hr : 0 ≤ z.re) :
      stackTime ≤ (((stackTime,0) : Plane)+W (X (z.re,z.im))).1 :=
    recentred_side h (good _ (gr' _ hz).1) (gr' _ hz).2 hr (den _ hz)
  have σ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  intro z hz hzr
  have Gz := good _ (gr' _ hz).1
  obtain ⟨b1,b2⟩ := D β w ψ (hβ.trans_le e1) (hw.trans_le e1) hψ _ Gz.close (side z hz hzr)
  have M0 : (0:ℝ) ≤ M := M.2
  have μ0 : 0 ≤ (max |β| ‖w‖)^2 := sq_nonneg _
  constructor
  · rw [curv z hz,abs_mul,σ1,one_mul]
    refine b1.trans (mul_le_mul_of_nonneg_right ?_ μ0)
    nlinarith [mul_nonneg hC M0]
  intro z' hz' hzr'
  have Gz' := good _ (gr' _ hz').1
  have b3 := b2 _ Gz'.close (side z' hz' hzr')
  rw [curv z hz,curv z' hz',← mul_sub,abs_mul,σ1,one_mul]
  refine b3.trans ?_
  have t1 : dist (((stackTime,0) : Plane)+W (X (z.re,z.im))) ((stackTime,0)+W (X (z'.re,z'.im))) ≤
      (2*M+1)*dist z z' := by
    rw [dist_add_left]
    have q1 := lip.dist_le_mul _ Gz.dom _ Gz'.dom
    have q2 := horizontal_expand good (gr' _ hz).1 (gr' _ hz').1
    have o1 : horizontal W ((b,p),(β,(w,ψ))) (X (z.re,z.im)) = (z.re,z.im) := congrArg Prod.fst (gr' _ hz).2
    have o2 : horizontal W ((b,p),(β,(w,ψ))) (X (z'.re,z'.im)) = (z'.re,z'.im) :=
      congrArg Prod.fst (gr' _ hz').2
    rw [o1,o2] at q2
    have q3 : ‖((z.re,z.im) : Plane)-(z'.re,z'.im)‖ ≤ dist z z' := by
      rw [dist_eq_norm]
      exact max_le (Complex.abs_re_le_norm (z-z')) (Complex.abs_im_le_norm (z-z'))
    rw [← dist_eq_norm] at q2
    have d0 : 0 ≤ dist z z' := dist_nonneg
    refine q1.trans ?_
    have q4 : dist (X (z.re,z.im)) (X (z'.re,z'.im)) ≤ 2*dist z z' := by linarith
    have := mul_le_mul_of_nonneg_left q4 M0
    nlinarith
  have := mul_le_mul_of_nonneg_left t1 (mul_nonneg hC μ0)
  linarith

end SteklovLean.Realization.Finite.InitialError
