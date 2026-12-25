module

public import SteklovLean.Realization.Finite.ArticleMiddleSmooth
public import SteklovLean.Realization.Finite.ArticleStackingMiddleGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The middle graphs of the stacking are smooth of infinite order on one ball. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ

/-- A differentiable right inverse of a smooth map of the plane is smooth. -/
theorem right_inverse_smooth {H X : Plane → Plane} {y : Plane} (hH : ContDiffAt ℝ ∞ H (X y))
    (hX : ContDiffAt ℝ 1 X y) (e : ∀ᶠ z in 𝓝 y, H (X z) = z) : ContDiffAt ℝ ∞ X y := by
  let A := fderiv ℝ H (X y)
  have dH : HasFDerivAt H A (X y) := (hH.differentiableAt (by simp)).hasFDerivAt
  have dX := (hX.differentiableAt (by simp)).hasFDerivAt
  have hc : A.comp (fderiv ℝ X y) = ContinuousLinearMap.id ℝ Plane :=
    (dH.comp y dX).unique ((hasFDerivAt_id y).congr_of_eventuallyEq e)
  have sur : Function.Surjective A.toLinearMap := fun v =>
    ⟨fderiv ℝ X y v,congrArg (fun L : Plane →L[ℝ] Plane => L v) hc⟩
  have inj : Function.Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr sur
  let i := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have di : HasFDerivAt H (i : Plane →L[ℝ] Plane) (X y) := dH
  have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg := hH.to_localInverse di n0
  rw [e.self_of_nhds] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [hX.continuousAt.eventually (hH.hasStrictFDerivAt' di n0).eventually_left_inverse,e]
    with z h1 h2
  rw [h2] at h1
  exact h1.symm

variable {W : Plane → Plane} {δ : ℝ} {J : Type} [Fintype J]

theorem marksInverse.near (h : marksInverse W δ) : ∀ᶠ x in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ W x ∧
    ContDiffAt ℝ ∞ (markBase W) x := by
  obtain ⟨ε,hε,H⟩ := nativeChart_smooth_uniform
  have h0 : ∀ᶠ x in 𝓝 (0 : Plane), W x ∈ ball (0 : Plane) ε :=
    h.smooth.continuousAt.eventually (by rw [h.zero]; exact ball_mem_nhds _ hε)
  have h1 : ∀ᶠ x in 𝓝 (0 : Plane), ContDiffAt ℝ 1 W x :=
    (h.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [h0,h1,ball_mem_nhds (0 : Plane) h.pos] with x x0 x1 x2
  have K := H (4/5) (by norm_num) le_rfl 0 (W x) x0
  rw [Real.Angle.toReal_zero] at K
  have hW : ContDiffAt ℝ ∞ W x := by
    refine right_inverse_smooth K.1 x1 ?_
    filter_upwards [isOpen_ball.mem_nhds x2] with z hz
    exact (h.inverse 0 z (ball_subset_closedBall hz)).1
  exact ⟨hW,ContDiffAt.comp (g := nativeBoundaryChartHeight (4/5) 0) (f := W) x K.2 hW⟩

theorem collar_field_near {ψ : ℝ} (hψ : ψ ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ∀ᶠ q in 𝓝 ((stackTime,ψ) : ℝ × ℝ),
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => BoundaryCollar.field (4/5) z.1 z.2) q := by
  have hu : IsUnit (BoundaryCollar.denominator (Real.exp (-(stackTime-Real.artanh (4/5))),ψ)) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    intro r
    rw [BoundaryCollar.denom_apply]
    dsimp only
    unfold stackTime
    simp only [sub_self,neg_zero,Real.exp_zero,one_mul]
    exact (boundaryRadialLogDenominator_closed_pos r.property hψ.1 hψ.2).ne'
  have hc : Continuous (fun q : ℝ × ℝ =>
      BoundaryCollar.denominator (Real.exp (-(q.1-Real.artanh (4/5))),q.2)) :=
    BoundaryCollar.denom_smooth.continuous.comp (by fun_prop)
  filter_upwards [(Units.isOpen.preimage hc).mem_nhds hu] with q hq
  exact BoundaryCollar.field_smooth (by norm_num) (by norm_num) hq

/-- The surface is smooth in a neighbourhood of each centre. -/
theorem middleSurface_near (h : marksInverse W δ) (ψ : J → ℝ)
    (hψ : ∀ j, ψ j ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ∀ᶠ z in 𝓝 ((((0,0),(0,(0,ψ))),0) : MiddleFrame J × Plane),
      ContDiffAt ℝ ∞ (middleSurface (J := J) W) z := by
  let x : MiddleFrame J × Plane := (((0,0),(0,(0,ψ))),0)
  obtain ⟨hB,hv,_⟩ := markBase_jet h
  have t2 : Tendsto (fun z : MiddleFrame J × Plane => z.2) (𝓝 x) (𝓝 0) := continuous_snd.continuousAt
  have cW : ContinuousAt (fun z : MiddleFrame J × Plane => W z.2) x :=
    ContinuousAt.comp (g := W) (f := fun z : MiddleFrame J × Plane => z.2) h.smooth.continuousAt
      continuousAt_snd
  have fld (j : J) : ∀ᶠ z : MiddleFrame J × Plane in 𝓝 x,
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => BoundaryCollar.field (4/5) q.1 q.2)
        (stackTime + (W z.2).1,z.1.2.2.2 j + (W z.2).2) := by
    have hq : ContinuousAt (fun z : MiddleFrame J × Plane =>
        (stackTime + (W z.2).1,z.1.2.2.2 j + (W z.2).2)) x := by
      have hj : ContinuousAt (fun z : MiddleFrame J × Plane => z.1.2.2.2 j) x :=
        (show Continuous (fun z : MiddleFrame J × Plane => z.1.2.2.2 j) by fun_prop).continuousAt
      exact (continuousAt_const.add cW.fst).prodMk (hj.add cW.snd)
    refine hq.eventually ?_
    have e : (stackTime + (W x.2).1,x.1.2.2.2 j + (W x.2).2) = (stackTime,ψ j) := by
      change (stackTime + (W 0).1,ψ j + (W 0).2) = _
      simp [h.zero]
    change ∀ᶠ y in 𝓝 (stackTime + (W x.2).1,x.1.2.2.2 j + (W x.2).2), _
    rw [e]
    exact collar_field_near (hψ j)
  let L := fun z : MiddleFrame J × Plane =>
    articleVerticalProductCLM (z.2,markBase W z.2 + middleHeight W (z.1.2,z.2))
  have cL : ContinuousAt L x := by
    have h1 : ContinuousAt (fun z : MiddleFrame J × Plane => markBase W z.2) x :=
      ContinuousAt.comp (g := markBase W) (f := fun z : MiddleFrame J × Plane => z.2)
        hB.continuousAt continuousAt_snd
    have h2 : ContinuousAt (fun z : MiddleFrame J × Plane => middleHeight W (z.1.2,z.2)) x :=
      ContinuousAt.comp (g := middleHeight (J := J) W)
        (f := fun z : MiddleFrame J × Plane => (z.1.2,z.2))
        (middleHeight_smooth h 0 0 ψ hψ).continuousAt (by fun_prop)
    exact articleVerticalProductCLM.continuous.continuousAt.comp
      (continuousAt_snd.prodMk (h1.add h2))
  have L0 : L x = 0 := by
    change articleVerticalProductCLM ((0:Plane),markBase W 0 + middleHeight W ((0,(0,ψ)),0)) = 0
    rw [hv,middleHeight_trivial,add_zero]
    exact map_zero _
  have hd : ∀ᶠ z in 𝓝 x, sphereChartDenom (L z) ≠ 0 := by
    have hc : ContinuousAt (fun z => sphereChartDenom (L z)) x :=
      sphereChartDenom_contDiff.continuous.continuousAt.comp cL
    exact hc.eventually_ne (by rw [L0]; simp [sphereChartDenom])
  have hso : ∀ᶠ z : MiddleFrame J × Plane in 𝓝 x, articleHalfRecenteringQTranspose z.1.1.1 z.1.1.2
      (sphereChart (L z)) + sphereChartXAxis ≠ 0 := by
    have cs : ContinuousAt (fun z => sphereChart (L z)) x := by
      have : ContinuousAt sphereChart (L x) := by
        rw [L0]
        exact (sphereChart_contDiffAt_of_denom_ne 0 (by simp [sphereChartDenom])).continuousAt
      exact ContinuousAt.comp (g := sphereChart) this cL
    have cq : ContinuousAt (fun z : MiddleFrame J × Plane =>
        articleHalfRecenteringQTranspose z.1.1.1 z.1.1.2 (sphereChart (L z)) + sphereChartXAxis) x :=
      (ContinuousAt.comp (g := fun z : (ℝ × ℝ) × ExteriorAmbient =>
        articleHalfRecenteringQTranspose z.1.1 z.1.2 z.2)
        (f := fun z : MiddleFrame J × Plane => (z.1.1,sphereChart (L z)))
        articleHalfRecenteringQTranspose_joint_contDiff.continuous.continuousAt
        (continuousAt_fst.fst.prodMk cs)).add continuousAt_const
    refine cq.eventually_ne ?_
    change articleHalfRecenteringQTranspose 0 0 (sphereChart (L x)) + _ ≠ 0
    rw [L0,sphereChart_zero,articleHalfRecenteringQTranspose_zero_parameters]
    intro e
    have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
    norm_num [sphereChartXAxis] at h
  filter_upwards [t2.eventually h.near,eventually_all.mpr fld,hd,hso] with z ⟨hW,hB'⟩ hf z1 z2
  have pW : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => W z.2) z :=
    ContDiffAt.comp (g := W) (f := fun z : MiddleFrame J × Plane => z.2) z hW contDiffAt_snd
  have pB : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => markBase W z.2) z :=
    ContDiffAt.comp (g := markBase W) (f := fun z : MiddleFrame J × Plane => z.2) z hB' contDiffAt_snd
  have fac : ContDiffAt ℝ ∞ (fun x => stackGraphDenom (markBase W) x * stackGraphArea (markBase W) x) z.2 := by
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (markBase W)) z.2 := hB'.fderiv_right (by simp)
    have e (v : Plane) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (markBase W) x v) z.2 :=
      hd.clm_apply contDiffAt_const
    have hs : ContDiffAt ℝ ∞ (stackGraphArea (markBase W)) z.2 :=
      ((contDiffAt_const.add ((e _).pow 2)).add ((e _).pow 2)).sqrt (by positivity)
    have hc : ContDiff ℝ ∞ sphereChartDenom := sphereChartDenom_contDiff.of_le le_top
    have hg : ContDiffAt ℝ ∞ (stackGraphDenom (markBase W)) z.2 := hc.contDiffAt.comp z.2
      (articleVerticalProductCLM.contDiff.contDiffAt.comp z.2 (contDiffAt_id.prodMk hB'))
    exact hg.mul hs
  have pf : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => middleField (z.1.2,W z.2)) z := by
    unfold middleField
    have h1 : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane =>
        z.1.2.1 * upsilon (4/5) (stackTime + (W z.2).1)) z := by fun_prop
    refine h1.add (ContDiffAt.sum fun j _ => ?_)
    have hw : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => z.1.2.2.1 j) z := by fun_prop
    exact hw.mul (ContDiffAt.comp (g := fun q : ℝ × ℝ => BoundaryCollar.field (4/5) q.1 q.2)
      (f := fun z : MiddleFrame J × Plane => (stackTime + (W z.2).1,z.1.2.2.2 j + (W z.2).2)) z
      (hf j) (by fun_prop))
  have pH : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane => middleHeight W (z.1.2,z.2)) z :=
    (ContDiffAt.comp (g := fun x => stackGraphDenom (markBase W) x * stackGraphArea (markBase W) x)
      (f := fun z : MiddleFrame J × Plane => z.2) z fac contDiffAt_snd).mul pf
  have hL : ContDiffAt ℝ ∞ L z := articleVerticalProductCLM.contDiff.contDiffAt.comp z
    (contDiffAt_snd.prodMk (pB.add pH))
  have hc : ContDiffAt ℝ ∞ (fun z => sphereChart (L z)) z :=
    ContDiffAt.comp (g := sphereChart) z ((sphereChart_contDiffAt_of_denom_ne _ z1).of_le le_top) hL
  have hq := recentering_contDiffAt (g := fun z : MiddleFrame J × Plane => z.1.1)
    (x := z) contDiffAt_fst.fst hc
  have hi : ContDiffAt ℝ ∞ (fun z : MiddleFrame J × Plane =>
      articleHalfRecenteringMap z.1.1.1 z.1.1.2 (L z)) z :=
    ContDiffAt.comp (g := sphereChartInverse) z
      ((sphereChartInverse_contDiffAt_of_not_southPole _ z2).of_le le_top) hq
  have pr (k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp z hi
  exact ((pr 0).prodMk (pr 1)).prodMk (pr 2)

/-- One ball of smoothness for all small frames and weights, and all angles in a cube. -/
theorem middleSurface_uniform_smooth (h : marksInverse W δ) {l u : ℝ} (hl : 0 < l)
    (hu : u < 2*Real.pi) : ∃ η : ℝ, 0 < η ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ), |b| < η → |p| < η →
      |β| < η → (∀ j, |w j| < η) → (∀ j, ψ j ∈ Icc l u) → ∀ x : Plane, ‖x‖ < η →
        ContDiffAt ℝ ∞ (middleSurface (J := J) W) (((b,p),(β,(w,ψ))),x) := by
  let K : Set (MiddleFrame J × Plane) :=
    (fun ψ : J → ℝ => (((0,0),(0,(0,ψ))),0)) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  have sub : K ⊆ interior {z | ContDiffAt ℝ ∞ (middleSurface (J := J) W) z} := by
    rintro _ ⟨ψ,hψ,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (middleSurface_near h ψ fun j =>
      ⟨hl.trans_le (hψ j (mem_univ j)).1,(hψ j (mem_univ j)).2.trans_lt hu⟩)
  obtain ⟨η,hη,H⟩ := hK.exists_thickening_subset_open isOpen_interior sub
  refine ⟨η,hη,fun b p β w ψ hb hp hβ hw hψ x hx => interior_subset (H ?_)⟩
  refine mem_thickening_iff.mpr ⟨(((0,0),(0,(0,ψ))),0),⟨ψ,fun j _ => hψ j,rfl⟩,?_⟩
  have hw' : ‖w‖ < η := (pi_norm_lt_iff hη).mpr hw
  simp only [Prod.dist_eq,dist_zero_right,dist_self,Real.norm_eq_abs]
  exact max_lt (max_lt (max_lt hb hp) (max_lt hβ (max_lt hw' hη))) (by simpa using hx)

/-- A graph over a smooth surface is smooth where its base point is. -/
theorem graphData.smooth_top {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : P × Plane → Plane × ℝ} {n : ℕ} (hn : 1 ≤ n) {δ ε C : ℝ} {π : P} {X : Plane → Plane}
    {G : Plane → ℝ} (g : graphData S n δ ε C π X G) {y : Plane} (hy : y ∈ ball (0 : Plane) ε)
    (hS : ContDiffAt ℝ ∞ S (π,X y)) : ContDiffAt ℝ ∞ G y := by
  have hs : ContDiffAt ℝ ∞ (fun x => S (π,x)) (X y) :=
    ContDiffAt.comp (g := S) (f := fun x : Plane => (π,x)) (X y) hS (by fun_prop)
  have near := isOpen_ball.mem_nhds hy
  have hX : ContDiffAt ℝ ∞ X y := by
    refine right_inverse_smooth (H := fun x => (S (π,x)).1) hs.fst
      ((g.smooth_base y hy).of_le (by exact_mod_cast hn)) ?_
    filter_upwards [near] with z hz
    exact congrArg Prod.fst (g.graph z hz)
  have h := ContDiffAt.comp (g := fun x => (S (π,x)).2) (f := X) y hs.snd hX
  apply h.congr_of_eventuallyEq
  filter_upwards [near] with z hz
  exact (congrArg Prod.snd (g.graph z hz)).symm

end SteklovLean.Realization.Finite.BridgeScale
