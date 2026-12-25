module

public import SteklovLean.Realization.Finite.ActualGraphHeightScaledHolder
public import SteklovLean.Realization.Finite.BoundaryKernelParameterLimit
public import SteklovLean.Realization.Finite.HorizontalSmoothInverse

@[expose] public section

/-! Joint finite-order bounds for the actual annulus graph near the critical
finite-doubling parameter. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

/-- The actual annulus graph height obtained from a parameter-dependent
inverse of the physical horizontal projection. -/
def articleAnnulusParametricInverseGraphHeight
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (articleAnnulusVerticalParam z.1.1 z.1.2 (g z)).2

/-- The actual vertical parametrization is jointly smooth in the annulus
parameter, marked angle, and source coordinates at a marked boundary point. -/
theorem articleAnnulusVerticalParam_joint_contDiffAt {c θ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        articleAnnulusVerticalParam z.1.1 z.1.2 z.2)
      ((c,θ),(Real.artanh c,θ)) := by
  have hchart := articleActualAnnulusChart_joint_contDiffAt
    (c := c) (θ := θ) (p := 0) (t := Real.artanh c) (φ := θ)
    hc hc1 rfl rfl
  have hmap : ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((z.1.1,z.1.2),((0 : ℝ),z.2)))
      ((c,θ),(Real.artanh c,θ)) := by
    fun_prop
  have hcomp : ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        articleActualAnnulusChart z.1.1 z.1.2 0 z.2.1 z.2.2)
      ((c,θ),(Real.artanh c,θ)) := by
    exact hchart.comp ((c,θ),(Real.artanh c,θ))
      (g := fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
        articleActualAnnulusChart z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
      (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((z.1.1,z.1.2),((0 : ℝ),z.2))) hmap
  exact articleAnnulusVerticalCoordinates_contDiff.contDiffAt.comp _ hcomp

/-- The actual annulus height has zero differential at its marked boundary
point, as follows from its physical meridian and angular tangent vectors. -/
theorem articleAnnulusVerticalParam_height_fderiv_zero {c θ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    fderiv ℝ (fun q : ℝ × ℝ =>
      (articleAnnulusVerticalParam c θ q).2) (Real.artanh c,θ) = 0 := by
  let F := articleAnnulusVerticalParam c θ
  let h := fun q : ℝ × ℝ => (F q).2
  change fderiv ℝ h (Real.artanh c,θ) = 0
  have hcd : ContDiffAt ℝ ∞ h (Real.artanh c,θ) := by
    exact (articleAnnulusVerticalParam_contDiffAt hc hc1 θ).snd
  have hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) θ) + sphereChartXAxis ≠ 0 := by
    rw [articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0]
    intro hh
    have hh' := congrArg (fun X : ExteriorAmbient => X.ofLp 0) hh
    norm_num [sphereChartXAxis] at hh'
  have hrad := articleAnnulusVerticalParam_boundary_derivative hc hc1 θ θ hX
  have hradHeight : HasDerivAt (fun t : ℝ => h (t,θ)) 0 (Real.artanh c) := by
    have hh := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt
      (Real.artanh c) hrad
    simpa [h,F,Function.comp_def] using hh
  have hang := articleAnnulusVerticalParam_angle_derivative hc hc1 θ
  have hangHeight : HasDerivAt (fun φ : ℝ => h (Real.artanh c,φ)) 0 θ := by
    have hh := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt
      θ hang
    simpa [h,F,Function.comp_def] using hh
  have hradPath : HasDerivAt (fun t : ℝ => (t,θ)) (1,0) (Real.artanh c) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hradChain : HasDerivAt (fun t : ℝ => h (t,θ))
      (fderiv ℝ h (Real.artanh c,θ) (1,0)) (Real.artanh c) := by
    simpa [Function.comp_def] using
      (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (Real.artanh c) hradPath
  have hradOne : (fderiv ℝ h (Real.artanh c,θ)) (1,0) = 0 :=
    hradChain.unique hradHeight
  have hangPath : HasDerivAt (fun φ : ℝ => (Real.artanh c,φ))
      (0,1) θ := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hangChain : HasDerivAt (fun φ : ℝ => h (Real.artanh c,φ))
      (fderiv ℝ h (Real.artanh c,θ) (0,1)) θ := by
    simpa [Function.comp_def] using
      (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ hangPath
  have hangUnit : (fderiv ℝ h (Real.artanh c,θ)) (0,1) = 0 :=
    hangChain.unique hangHeight
  apply ContinuousLinearMap.ext
  intro v
  rcases v with ⟨x,y⟩
  have hv : ((x,y) : ℝ × ℝ) = x • (1,0) + y • (0,1) := by
    ext <;> simp
  rw [hv,map_add,map_smul,map_smul,hradOne,hangUnit]
  simp

/-- Compact chart jet bounds can be made simultaneous for every order up to
a fixed finite order on one common neighbourhood. -/
theorem compact_chart_jet_bound_all {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (K : Set E) (hK : IsCompact K) (n : ℕ)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x ∈ Metric.thickening ε K,
      ContDiffAt ℝ (n+1) f x ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  induction n with
  | zero =>
      obtain ⟨ε,C,hε,hC,hjets⟩ := compact_chart_jet_bound f K hK 0 hf
      refine ⟨ε,C,hε,hC,?_⟩
      intro x hx
      obtain ⟨hcd,hjet⟩ := hjets x hx
      refine ⟨hcd,?_⟩
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa only [norm_iteratedFDeriv_zero] using hjet
  | succ n ih =>
      obtain ⟨ε₁,C₁,hε₁,hC₁,hjets₁⟩ := ih
      obtain ⟨ε₂,C₂,hε₂,hC₂,hjets₂⟩ :=
        compact_chart_jet_bound f K hK (n+1) hf
      let ε := min ε₁ ε₂
      let C := max C₁ C₂
      have hε : 0 < ε := lt_min hε₁ hε₂
      have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
      refine ⟨ε,C,hε,hC,?_⟩
      intro x hx
      have hx₁ : x ∈ Metric.thickening ε₁ K :=
        Metric.thickening_mono (min_le_left ε₁ ε₂) K hx
      have hx₂ : x ∈ Metric.thickening ε₂ K :=
        Metric.thickening_mono (min_le_right ε₁ ε₂) K hx
      obtain ⟨hcd₁,hjet₁⟩ := hjets₁ x hx₁
      obtain ⟨hcd₂,hjet₂⟩ := hjets₂ x hx₂
      refine ⟨?_,?_⟩
      · simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hcd₂
      · intro j hj
        rcases le_or_gt j n with hjn | hjn
        · exact (hjet₁ j hjn).trans (le_max_left _ _)
        · have hjlast : j = n+1 := by omega
          subst j
          exact hjet₂.trans (le_max_right _ _)


/-- One genuine inverse chart controls all finite jets of the actual
annulus graph in a common neighbourhood of the critical parameter, marked
angle, and target. Nearby parameter slices have the exact marked center and
zero first jet. -/
theorem articleCriticalAnnulus_inverse_graph_local_jets (k : ℕ) :
    ∃ (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (ε C : ℝ),
      0 < ε ∧ 0 < C ∧
      g ((realizationCriticalParameter 0,0),(0 : ℝ × ℝ)) =
        (Real.artanh (realizationCriticalParameter 0),0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (realizationCriticalParameter 0,0),
        g ((p,(0 : ℝ × ℝ))) = (Real.artanh p.1,p.2)) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (realizationCriticalParameter 0,0),
        fderiv ℝ (fun w : ℝ × ℝ =>
          articleAnnulusParametricInverseGraphHeight g (p,w)) 0 = 0) ∧
      ∀ z ∈ Metric.ball
          ((realizationCriticalParameter 0,0),(0 : ℝ × ℝ)) ε,
        articleJointHorizontalProjection (z.1,g z) = z.2 ∧
        ContDiffAt ℝ (k+1) g z ∧
        ContDiffAt ℝ (k+1) (articleAnnulusParametricInverseGraphHeight g) z ∧
        ∀ j ≤ k,
          ‖iteratedFDeriv ℝ j (articleAnnulusParametricInverseGraphHeight g) z‖ ≤ C := by
  let c₀ := realizationCriticalParameter 0
  have hc₀ : 0 < c₀ := by
    dsimp [c₀, realizationCriticalParameter]
    exact Real.sqrt_pos.2 (by norm_num)
  have hsq : c₀^2 = (1/2 : ℝ) := by
    dsimp [c₀, realizationCriticalParameter]
    norm_num [Real.sq_sqrt]
  have hc₀1 : c₀ < 1 := by nlinarith [hc₀, hsq]
  let z₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((c₀,0),(0 : ℝ × ℝ))
  let q₀ : ℝ × ℝ := (Real.artanh c₀,0)
  have hcenter0 := articleJointHorizontalProjection_center (θ := 0) hc₀ hc₀1
  obtain ⟨g,hg,hg0,he,hiff⟩ := horizontal_exists_smooth_inverse
    (H := articleJointHorizontalProjection) (p := (c₀,0)) (q := q₀) hc₀
    (articleJointHorizontalProjection_contDiffAt hc₀ hc₀1)
    (articleJointHorizontalProjection_partial hc₀ hc₀1)
  rw [hcenter0] at hg hg0 he hiff
  have hg0' : g z₀ = q₀ := by
    simpa [z₀,q₀] using hg0
  have hartanh : ContinuousAt Real.artanh c₀ := by
    have hden : 1-c₀ ≠ 0 := by linarith
    have hfrac : ContDiffAt ℝ ∞ (fun x : ℝ => (1+x)/(1-x)) c₀ := by
      apply ContDiffAt.div <;> try fun_prop
      change 1-c₀ ≠ 0
      exact hden
    have hfrac0 : (1+c₀)/(1-c₀) ≠ 0 := by
      apply div_ne_zero <;> linarith
    have hfracpos : 0 < (1+c₀)/(1-c₀) := by positivity
    have hArtanh : ContDiffAt ℝ ∞ Real.artanh c₀ := by
      unfold Real.artanh
      apply ContDiffAt.log
      · exact hfrac.sqrt hfrac0
      · exact (Real.sqrt_pos.2 hfracpos).ne'
    exact hArtanh.continuousAt
  have hcenterMap : ContinuousAt
      (fun p : ℝ × ℝ => ((p,(0 : ℝ × ℝ)),(Real.artanh p.1,p.2)))
      (c₀,0) := by
    have hfirst : ContinuousAt (fun p : ℝ × ℝ => (p,(0 : ℝ × ℝ))) (c₀,0) := by
      fun_prop
    have hartanhFst : ContinuousAt
        (fun p : ℝ × ℝ => Real.artanh p.1) (c₀,0) := by
      change Tendsto (fun p : ℝ × ℝ => Real.artanh p.1)
        (𝓝 (c₀,0)) (𝓝 (Real.artanh c₀))
      exact hartanh.tendsto.comp continuous_fst.continuousAt.tendsto
    have hsecond : ContinuousAt
        (fun p : ℝ × ℝ => (Real.artanh p.1,p.2)) (c₀,0) := by
      exact hartanhFst.prodMk continuous_snd.continuousAt
    exact hfirst.prodMk hsecond
  have hiff0 : ∀ᶠ v : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)
      in 𝓝 (((c₀,0),(0 : ℝ × ℝ)),q₀),
      articleJointHorizontalProjection (v.1.1,v.2) = v.1.2 ↔ g v.1 = v.2 := by
    simpa [q₀] using hiff
  have hcenterMatch : ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀,0),
      g ((p,(0 : ℝ × ℝ))) = (Real.artanh p.1,p.2) := by
    have hevent := hcenterMap.eventually hiff0
    have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (c₀,0) :=
      continuous_fst.continuousAt
    have hrange := hfst.eventually
      ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).mem_nhds
        (show c₀ ∈ Ioo (0 : ℝ) 1 from ⟨hc₀, hc₀1⟩))
    filter_upwards [hevent,hrange] with p hiffp hp
    have hcenter := articleJointHorizontalProjection_center (θ := p.2) hp.1 hp.2
    have hiffp' : articleJointHorizontalProjection
        (p,(Real.artanh p.1,p.2)) = 0 ↔
        g ((p,(0 : ℝ × ℝ))) = (Real.artanh p.1,p.2) := by
      simpa using hiffp
    exact hiffp'.mp hcenter
  have hJ : ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        articleAnnulusVerticalParam z.1.1 z.1.2 z.2)
      ((c₀,0),q₀) := by
    simpa [q₀] using articleAnnulusVerticalParam_joint_contDiffAt hc₀ hc₀1
  let f := articleAnnulusParametricInverseGraphHeight g
  have hsource : ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1,g z)) z₀ := by
    have hg' : ContDiffAt ℝ ∞ g z₀ := by
      simpa [z₀] using hg
    have hfst : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1) z₀ := by
      fun_prop
    exact hfst.prodMk hg'
  have hf : ContDiffAt ℝ ∞ f z₀ := by
    change ContDiffAt ℝ ∞
      ((fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
        (articleAnnulusVerticalParam y.1.1 y.1.2 y.2).2) ∘
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1,g z))) z₀
    have hJ' : ContDiffAt ℝ ∞
        (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
          (articleAnnulusVerticalParam y.1.1 y.1.2 y.2).2)
        (z₀.1,g z₀) := by
      rw [hg0']
      exact hJ.snd
    exact hJ'.comp z₀ hsource
  obtain ⟨ε₀,C,hε₀,hC,hjets⟩ :=
    compact_chart_jet_bound_all f {z₀} isCompact_singleton k
      (by
        intro z hz
        have hz' : z = z₀ := by simpa using hz
        subst z
        exact hf)
  obtain ⟨εg,Cg,hεg,hCg,hgjets⟩ :=
    compact_chart_jet_bound_all g {z₀} isCompact_singleton (k+1)
      (by
        intro z hz
        have hz' : z = z₀ := by simpa using hz
        subst z
        simpa [z₀] using hg)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp he
  let ε := min εg (min ε₀ δ)
  have hε : 0 < ε := lt_min hεg (lt_min hε₀ hδ)
  have hparamEmbed : ContinuousAt
      (fun p : ℝ × ℝ => (p,(0 : ℝ × ℝ))) (c₀,0) := by
    fun_prop
  have hparamBall : ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀,0),
      (p,(0 : ℝ × ℝ)) ∈ Metric.ball z₀ ε := by
    exact hparamEmbed.eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hfst' : ContinuousAt (fun p : ℝ × ℝ => p.1) (c₀,0) :=
    continuous_fst.continuousAt
  have hrange' := hfst'.eventually
    ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).mem_nhds
      (show c₀ ∈ Ioo (0 : ℝ) 1 from ⟨hc₀,hc₀1⟩))
  have hgraphDerivative : ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀,0),
      fderiv ℝ (fun w : ℝ × ℝ =>
        articleAnnulusParametricInverseGraphHeight g (p,w)) 0 = 0 := by
    filter_upwards [hcenterMatch,hparamBall,hrange'] with p hmatch hpball hp
    have hthickG : (p,(0 : ℝ × ℝ)) ∈ Metric.thickening εg {z₀} := by
      exact Metric.mem_thickening_iff.mpr ⟨z₀,Set.mem_singleton _,
        Metric.ball_subset_ball (min_le_left εg (min ε₀ δ)) hpball⟩
    have hgparam : ContDiffAt ℝ (k+1) g (p,(0 : ℝ × ℝ)) :=
      ((hgjets (p,(0 : ℝ × ℝ)) hthickG).1).of_le
        (by exact_mod_cast (show k+1 ≤ (k+1)+1 by omega))
    have hgparam1 : ContDiffAt ℝ 1 g (p,(0 : ℝ × ℝ)) :=
      hgparam.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))
    let V := fun q : ℝ × ℝ =>
      (articleAnnulusVerticalParam p.1 p.2 q).2
    let G := fun w : ℝ × ℝ => g (p,w)
    have hVcd : ContDiffAt ℝ 1 V (Real.artanh p.1,p.2) := by
      exact (articleAnnulusVerticalParam_contDiffAt hp.1 hp.2 p.2).snd.of_le
        (by norm_num)
    have hVder : fderiv ℝ V (Real.artanh p.1,p.2) = 0 := by
      simpa [V] using articleAnnulusVerticalParam_height_fderiv_zero hp.1 hp.2
    have hGcd : ContDiffAt ℝ 1 G 0 := by
      exact hgparam1.comp 0 (by fun_prop)
    have hGdiff : DifferentiableAt ℝ G 0 := hGcd.differentiableAt (by norm_num)
    have hVdiff : DifferentiableAt ℝ V (Real.artanh p.1,p.2) :=
      hVcd.differentiableAt (by norm_num)
    have hG0 : G 0 = (Real.artanh p.1,p.2) := by simpa [G] using hmatch
    have hVdiff' : DifferentiableAt ℝ V (G 0) := by simpa [hG0] using hVdiff
    have hcomp := hVdiff'.hasFDerivAt.comp 0 hGdiff.hasFDerivAt
    have hcomposeDeriv : fderiv ℝ (V ∘ G) 0 = 0 := by
      rw [hcomp.fderiv,hG0,hVder]
      simp
    have hfun : (fun w : ℝ × ℝ =>
        articleAnnulusParametricInverseGraphHeight g (p,w)) = V ∘ G := by
      funext w
      rfl
    simpa only [hfun] using hcomposeDeriv
  refine ⟨g,ε,C,hε,hC,?_,hcenterMatch,hgraphDerivative,?_⟩
  · simpa [z₀,q₀,c₀] using hg0
  · intro z hz
    have hzg : z ∈ Metric.ball z₀ εg :=
      Metric.ball_subset_ball (min_le_left εg (min ε₀ δ)) hz
    have hz₀ : z ∈ Metric.ball z₀ ε₀ :=
      Metric.ball_subset_ball ((min_le_right εg (min ε₀ δ)).trans
        (min_le_left ε₀ δ)) hz
    have hzδ : z ∈ Metric.ball z₀ δ :=
      Metric.ball_subset_ball ((min_le_right εg (min ε₀ δ)).trans
        (min_le_right ε₀ δ)) hz
    have hthick : z ∈ Metric.thickening ε₀ {z₀} := by
      exact Metric.mem_thickening_iff.mpr ⟨z₀, Set.mem_singleton _, hz₀⟩
    refine ⟨?_, ((hgjets z (by
      exact Metric.mem_thickening_iff.mpr ⟨z₀,Set.mem_singleton _,hzg⟩)).1).of_le
        (by exact_mod_cast (show k+1 ≤ (k+1)+1 by omega)),
      (hjets z hthick).1, (hjets z hthick).2⟩
    have heq := hsub hzδ
    simpa [z₀] using heq


end SteklovLean.Realization.Finite


