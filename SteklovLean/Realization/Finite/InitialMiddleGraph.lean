module

public import SteklovLean.Realization.Finite.ArticleDoublingTaylor
public import SteklovLean.Realization.Finite.ArticleMiddlePhysicalHolder
public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness
public import SteklovLean.Realization.Finite.BridgeCurvatureLemma
public import SteklovLean.Realization.Finite.ConformalGraphTrace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The middle graph at the half centres of the doubling

In the doubling the middle graph at a boundary mark is the graph of the critical annulus itself in
the sphere chart. It has all properties required of the middle graph in the bridge curvature lemma,
with zero mean curvature defect and zero trace coefficient, uniformly along the critical branch.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- The inverse horizontal projection chosen on a ball is smooth. -/
theorem inverse_smooth : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
    let c := realizationCriticalParameter d
    ∀ (W : Plane → Plane) (x : Plane), ‖x‖ < δ →
      (∀ᶠ y in 𝓝 x, ‖W y‖ ≤ 4*‖y‖ ∧ nativeBoundaryHorizontal c φ.toReal (W y) = y) →
        ContDiffAt ℝ ∞ W x := by
  obtain ⟨ε₁,h₁,H⟩ := nativeChart_smooth_uniform
  obtain ⟨ε₂,h₂,D⟩ := criticalBranch_native_normalized_displacement 0
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min h₁ h₂
  refine ⟨ε/4,by positivity,?_⟩
  intro d hd hd1 φ c W x hx hW
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  have hc1 : c ≤ 4/5 := by
    have h : c^2 = (1-d)/2 := by
      unfold c realizationCriticalParameter
      rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
    nlinarith
  have s₁ : ball (0 : Plane) ε ⊆ ball 0 ε₁ := ball_subset_ball (min_le_left _ _)
  have s₂ : ball (0 : Plane) ε ⊆ ball 0 ε₂ := ball_subset_ball (min_le_right _ _)
  have g (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h) : ContDiffAt ℝ ∞ (fun y => h (W y)) x :=
    graph_smooth_of_lipschitz (h := h) (by linarith)
      (fun w hw => (H c hc hc1 φ w (s₁ hw)).1) (fun w _ => hh.contDiffAt)
      ((D d hd hd1 φ).2.1.mono s₂) (by linarith)
      (hW.mono fun y hy => ⟨W y,hy.1,hy.2,rfl⟩)
  exact (g Prod.fst contDiff_fst).prodMk (g Prod.snd contDiff_snd)

/-- The physical point of the graph lies on the framed annulus. -/
theorem graph_point {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {θ : ℝ} {w y : Plane} {b : ℝ}
    (hw : ‖w‖ ≤ 4*‖y‖) (h1 : nativeBoundaryHorizontal c θ w = y)
    (h2 : nativeBoundaryChartHeight c θ w = b) :
    let X := framed c θ (Real.artanh c+w.1,θ+w.2)
    X + sphereChartXAxis ≠ 0 ∧ sphereChartInverse X = WithLp.toLp 2 ![y.1,y.2,b] := by
  intro X
  have hf : X = articleAnnulusInverseFrameLinear c θ 0
      (annulusPosition c (Real.artanh c+w.1) (θ+w.2)) := add_zero _
  have e : sphereChartInverse X = WithLp.toLp 2 ![y.1,y.2,b] := by
    rw [← h1,← h2,hf]
    ext i
    fin_cases i <;> rfl
  refine ⟨fun h => ?_,e⟩
  have z : sphereChartInverse X = 0 := by simp [sphereChartInverse,h]
  have hy : y = 0 := by
    rw [← h1]
    let X' := articleAnnulusInverseFrameLinear c θ 0
      (annulusPosition c (Real.artanh c+w.1) (θ+w.2))
    change ((sphereChartInverse X').ofLp 0,(sphereChartInverse X').ofLp 1) = 0
    rw [show X' = X from hf.symm]
    change ((sphereChartInverse X).ofLp 0,(sphereChartInverse X).ofLp 1) = 0
    rw [z]
    rfl
  have hw0 : w = 0 := by
    rw [hy,norm_zero,mul_zero] at hw
    exact norm_le_zero_iff.mp hw
  have hX : X = sphereChartXAxis := by
    rw [hf]
    simp only [hw0,Prod.fst_zero,Prod.snd_zero,add_zero]
    exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
  rw [hX] at h
  have := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
  norm_num [sphereChartXAxis] at this

/-- Every graph over the marked chart of the critical annulus is minimal in the exterior. -/
theorem middle_minimal : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
    let c := realizationCriticalParameter d
    ∀ (B : Plane → ℝ) (r : ℝ), r ≤ δ → (∀ x ∈ ball (0 : Plane) r, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
        nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x) →
      ∀ z : ℂ, (z.re,z.im) ∈ ball (0 : Plane) r → ContDiffAt ℝ ∞ B (z.re,z.im) →
        BridgeTail.graphCurv true (BridgeScale.pull B) z = 0 := by
  obtain ⟨δ,hδ,smooth⟩ := inverse_smooth
  refine ⟨δ,hδ,?_⟩
  intro d hd hd1 φ c B r hr hB z hz hs
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  choose! W hW using hB
  let j : ℂ → Plane := fun z => (z.re,z.im)
  have hj : ContDiff ℝ ∞ j := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
  have sW : ContDiffAt ℝ ∞ W (j z) := smooth d hd hd1 φ W _ ((mem_ball_zero_iff.mp hz).trans_le hr) <| by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using ⟨(hW y hy).1,(hW y hy).2.1⟩
  have pt (y : ℂ) (hy : j y ∈ ball (0 : Plane) r) :=
    graph_point hc.1 hc.2 (hW _ hy).1 (hW _ hy).2.1 (hW _ hy).2.2
  have hv (y : ℂ) : horizontalEndGraphPoint (BridgeScale.pull B) y =
      WithLp.toLp 2 ![(j y).1,(j y).2,B (j y)] := rfl
  have hf : ContDiffAt ℝ ∞ (BridgeScale.pull B) z :=
    ContDiffAt.comp (g := B) (f := j) z hs hj.contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun y => ((Real.artanh c+(W (j y)).1,φ.toReal+(W (j y)).2) : Plane)) z := by
    have h : ContDiffAt ℝ ∞ (fun y => W (j y)) z :=
      ContDiffAt.comp (g := W) (f := j) z sW hj.contDiffAt
    exact (contDiffAt_const.add h.fst).prodMk (contDiffAt_const.add h.snd)
  refine graph_minimal hc.1 hc.2 φ.toReal (hf.of_le (by simp)) (hq.of_le (by simp)) ?_ ?_
  · have p := pt z hz
    rw [hv,← p.2,sphereChartDenom_sphereChartInverse _ p.1]
    have : ‖framed c φ.toReal (Real.artanh c+(W (j z)).1,φ.toReal+(W (j z)).2) + sphereChartXAxis‖ ≠ 0 :=
      norm_ne_zero_iff.mpr p.1
    positivity
  · filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)] with y hy
    have p := pt y hy
    change sphereChart (horizontalEndGraphPoint (BridgeScale.pull B) y) = _
    rw [hv,← p.2,sphereChart_rightInverse _ p.1]
    rfl

/-- The Hessian at the mark is diagonal and trace free, and the Neumann condition holds. -/
theorem middle_hessian : ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
    let c := realizationCriticalParameter d
    ∀ (B : Plane → ℝ) (δ : ℝ), 0 < δ → (∀ x ∈ ball (0 : Plane) δ, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
        nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x) →
      (∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y)) 0 0) ∧
      ∃ k : ℝ, fderiv ℝ (fderiv ℝ B) 0 = BridgeCurvature.middleHessian k 0 := by
  obtain ⟨ε,hε,inj⟩ := criticalBranch_native_horizontal_uniform_injective
  intro d hd hd1 φ c B δ hδ hB
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  obtain ⟨e0,G,r,_,hr,_,hG,_,_,hn,hxy,hyx,tr,_,he⟩ :=
    doubling_middle_taylor (α := 1/2) hc.1 hc.2 (by norm_num) (by norm_num)
  obtain ⟨_,ht,h0,hg⟩ := he φ.toReal
  set e := articleActualAnnulusVerticalChartAt e0 φ.toReal
  have t0 : (0:Plane) ∈ e.target := ht (mem_ball_self hr)
  have cont : Tendsto (fun y => e.symm y - (Real.artanh c,φ.toReal)) (𝓝 0) (𝓝 0) := by
    have h := (e.continuousAt_symm t0).tendsto.sub_const (Real.artanh c,φ.toReal)
    rwa [h0,sub_self] at h
  have ev : B =ᶠ[𝓝 0] G := by
    filter_upwards [cont.eventually (ball_mem_nhds _ hε),e.open_target.mem_nhds t0,
      ball_mem_nhds (0:Plane) hδ,ball_mem_nhds (0:Plane) (show 0 < ε/4 by positivity)] with y h1 h2 h3 h4
    obtain ⟨w,hw,w1,w2⟩ := hB y h3
    have g := hg y h2
    set v := e.symm y - (Real.artanh c,φ.toReal)
    have hv : ((Real.artanh c+v.1,φ.toReal+v.2) : Plane) = e.symm y := by ext <;> simp [v]
    have v1 : nativeBoundaryHorizontal c φ.toReal v = y := by
      unfold nativeBoundaryHorizontal articleHorizontalProjection
      rw [hv,g]
    have v2 : nativeBoundaryChartHeight c φ.toReal v = G y := by
      unfold nativeBoundaryChartHeight
      rw [hv,g]
    have hw' : w ∈ ball (0:Plane) ε := by
      rw [mem_ball,dist_zero_right] at h4 ⊢
      linarith
    rw [← w2,← v2,inj d hd hd1 φ hw' h1 (w1.trans v1.symm)]
  constructor
  · have line : Tendsto (fun y : ℝ => ((0,y) : Plane)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [hn,line.eventually ev.eventuallyEq_nhds] with y h1 h2
    have lx : Tendsto (fun x : ℝ => ((x,y) : Plane)) (𝓝 0) (𝓝 (0,y)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    exact h1.congr_of_eventuallyEq (lx.eventually h2)
  · rw [(ev.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    refine ⟨fderiv ℝ (fderiv ℝ G) 0 (1,0) (1,0),?_⟩
    have tr' : fderiv ℝ (fderiv ℝ G) 0 (0,1) (0,1) = -fderiv ℝ (fderiv ℝ G) 0 (1,0) (1,0) := by
      have : fderiv ℝ (fderiv ℝ G) 0 (1,0) (1,0) + fderiv ℝ (fderiv ℝ G) 0 (0,1) (0,1) = 0 := tr
      linarith
    ext <;> simp [BridgeCurvature.middleHessian,hxy,hyx,tr']

/-- **The middle graph at a half centre of the doubling.** All constants are uniform in the
parameter of the critical branch and in the mark. -/
theorem doubling_half_middle {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 < K ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      ∃ (B : Plane → ℝ) (k : ℝ), Continuous B ∧
        (∀ x ∈ ball (0 : Plane) r₀, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
          nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x) ∧
        (∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y)) 0 0) ∧
        BridgeTail.MiddleGraph true α K r₀ k 0 0 B := by
  obtain ⟨δ₁,K,h₁,hK,H⟩ := criticalBranch_middle_graph
  obtain ⟨δ₂,h₂,M⟩ := middle_minimal
  let r := min (min δ₁ δ₂) 1
  have hr : 0 < r := lt_min (lt_min h₁ h₂) one_pos
  have r1 : r ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ 1 := min_le_right _ _
  refine ⟨r,(r⁻¹)^(6+1)*(K*r^2),hr,by positivity,?_⟩
  intro d hd hd1 φ c
  obtain ⟨B,cB,B0,dB,hw,hn⟩ := H d hd hd1 φ
  have hw' (x) (hx : x ∈ ball (0 : Plane) r) : ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
      nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x := by
    obtain ⟨w,a,b,e,_⟩ := hw x (ball_subset_ball r1 hx)
    exact ⟨w,a,b,e⟩
  obtain ⟨neu,k,hess⟩ := middle_hessian d hd hd1 φ B r hr hw'
  obtain ⟨m,n,_⟩ := hn r hr r1 α ha ha1
  have zero (z : ℂ) (hz : (z.re,z.im) ∈ ball (0 : Plane) r) :
      BridgeTail.graphCurv true (BridgeScale.pull B) z = 0 :=
    M d hd hd1 φ B r r2 hw' z hz (hw _ (ball_subset_ball r1 hz)).choose_spec.2.2.2
  have sup (z : ℂ) : ‖((z.re,z.im) : Plane)‖ ≤ ‖z‖ :=
    max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  refine ⟨B,k,cB,hw',neu,?_⟩
  refine ⟨fun x hx => (hw x (ball_subset_ball r1 hx)).choose_spec.2.2.2.contDiffWithinAt,
    m.change_radius one_pos,?_,B0,dB,hess,?_,?_⟩
  · refine (scaledHolderNorm_radius_le m one_pos (Λ := r⁻¹) ((one_le_inv₀ hr).mpr r3)
      (inv_mul_cancel₀ hr.ne').ge).trans ?_
    exact mul_le_mul_of_nonneg_left n (by positivity)
  · rw [zero 0 (by simpa using hr),abs_zero]
  · intro R hR hRr
    have z0 (x : ℂ) (hx : x ∈ BridgeTail.ringP true R) :
        BridgeTail.graphCurv true (BridgeScale.pull B) x = 0 := by
      apply zero
      rw [mem_ball_zero_iff]
      linarith [sup x,hx.2.1]
    intro x hx
    refine ⟨by simp [z0 x hx],fun y hy => by simp [z0 x hx,z0 y hy]⟩

end SteklovLean.Realization.Finite.InitialError
