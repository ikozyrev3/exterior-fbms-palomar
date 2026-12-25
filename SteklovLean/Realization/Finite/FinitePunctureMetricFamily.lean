module

public import SteklovLean.Realization.Finite.ConformalPunctureEndEquivalence
public import SteklovLean.Realization.Finite.ConformalPunctureSeparation
public import SteklovLean.Realization.Finite.DisjointConformalPunctures
public import SteklovLean.Realization.Finite.GraphConformalPuncture
public import SteklovLean.Realization.Finite.RegularTailMetricInputs
public import SteklovLean.Realization.Finite.SmoothGraphConformalCoordinates
public import SteklovLean.Realization.Finite.SmoothSourcePuncture
public import SteklovLean.Realization.Finite.SourcePunctureMetricTensor

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Transfer a proved planar tensor identity to a smooth density for the SAME
original-source chart. Surjectivity of its coordinate differential is derived. -/
theorem ArticleExteriorMinimalSurface.lift_chart_metric_density
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : OpenPartialHomeomorph ℂ ℂ) (q : OpenPartialHomeomorph M ℂ)
    (hqs : q.source = (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) ''
      {z | z.1 ∈ p.source})
    (hread : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1)
    (hq : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ q q.source)
    (hqi : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ q.symm q.target)
    (a : ℂ → ℝ) (ha : ContDiffOn ℝ ∞ a p.source)
    (hm : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, z.1 ∈ p.source →
      0 < a z.1 ∧ ∀ v w : ℂ, inner ℝ (fderiv ℝ p z.1 v) (fderiv ℝ p z.1 w) =
        a z.1 * pullbackInner F (G.parameter z : M)
          (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 v)
          (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 w)) :
    ∃ μ : ℂ → ℝ, ContDiffOn ℝ ∞ μ q.target ∧ (∀ y ∈ q.target, 0 < μ y) ∧
      ∀ x ∈ q.source, ∀ V W : TangentSpace (𝓡∂ 2) x,
        pullbackInner F x V W = μ (q x) *
          inner ℝ (mvfderiv (𝓡∂ 2) q x V) (mvfderiv (𝓡∂ 2) q x W) := by
  have hmap : MapsTo G.horizontal q.source p.source := by
    rw [hqs]
    rintro x ⟨z,hz,rfl⟩
    rwa [G.horizontal_parameter]
  let κ : M → ℝ := fun x ↦ a (G.horizontal x)
  have hκ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ q.source := by
    intro x hx
    exact (((ha.contDiffAt (p.open_source.mem_nhds (hmap hx))).contMDiffAt).comp x
      (S.horizontal_contMDiff_infty F G x)).contMDiffWithinAt
  have hk : ∀ x ∈ q.source, 0 < κ x ∧ ∀ V W : TangentSpace (𝓡∂ 2) x,
      inner ℝ (mvfderiv (𝓡∂ 2) q x V) (mvfderiv (𝓡∂ 2) q x W) = κ x * pullbackInner F x V W := by
    intro x hx
    rw [hqs] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hqx : (G.parameter z : M) ∈ q.source := by rw [hqs]; exact ⟨z,hz,rfl⟩
    dsimp only [κ]
    rw [G.horizontal_parameter]
    refine ⟨(hm z hz).1,?_⟩
    intro V W
    change inner ℝ (mvfderiv (𝓡∂ 2) q (G.parameter z : M) V)
      (mvfderiv (𝓡∂ 2) q (G.parameter z : M) W) = a z.1 * _
    exact G.lift_chart_full_tensor F p q hread z
      ((hq.contMDiffAt (q.open_source.mem_nhds hqx)).mdifferentiableAt (by simp)) _ (hm z hz).2 V W
  let μ : ℂ → ℝ := fun y ↦ (κ (q.symm y))⁻¹
  have hc : ContDiffOn ℝ ∞ (fun y ↦ κ (q.symm y)) q.target :=
    (hκ.comp hqi (fun y hy ↦ q.map_target hy)).contDiffOn
  have hpos : ∀ y ∈ q.target, 0 < κ (q.symm y) := fun y hy ↦ (hk _ (q.map_target hy)).1
  refine ⟨μ,hc.inv (fun y hy ↦ ne_of_gt (hpos y hy)),fun y hy ↦ inv_pos.mpr (hpos y hy),?_⟩
  intro x hx V W
  simp only [μ,q.left_inv hx,(hk x hx).2 V W,← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt (hk x hx).1),one_mul]

theorem ArticleExteriorMinimalSurface.source_puncture_smooth_metric_end_equivalence_exists
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ q : OpenPartialHomeomorph M ℂ, ∃ μ : ℂ → ℝ, ∃ Q L : ℝ,
      0 < Q ∧ q.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < Q⁻¹} ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ q q.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ q.symm q.target ∧
      G.tail L ⊆ q.source ∧ q.source ⊆ G.source ∧
      ContDiffOn ℝ ∞ μ q.target ∧ (∀ y ∈ q.target, 0 < μ y) ∧
      (∀ x ∈ q.source, ∀ V W : TangentSpace (𝓡∂ 2) x,
        pullbackInner F x V W = μ (q x) *
          inner ℝ (mvfderiv (𝓡∂ 2) q x V) (mvfderiv (𝓡∂ 2) q x W)) ∧
      ∀ (α : Type*) (l : Filter α) (z : α → M),
        Tendsto z l (nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous)) ↔
          (∀ᶠ a in l, z a ∈ q.source) ∧ Tendsto (fun a ↦ q (z a)) l (𝓝[≠] (0 : ℂ)) := by
  obtain ⟨u,e,P,Q,L,hPG,hPQ,he,hes,het,hce,hci,htail,hsource,hdu,hb,hm⟩ :=
    S.graph_global_conformal_exterior_chart_smooth_exists F G
  have hQ : 0 < Q := G.radius_pos.trans (hPG.trans_le hPQ)
  obtain ⟨p,hp,hps,hpt,hcp,hcip⟩ := complex_exterior_reciprocal_chart_of_contDiffOn e hQ het hce hci
  have hsub : p.source ⊆ {z : ℂ | G.radius < ‖z‖} := by rwa [hps]
  obtain ⟨q,hqt,hqs,hread⟩ := G.lift_planar_chart p hsub
  obtain ⟨hq,hqi⟩ := S.lift_chart_contMDiff_infty F G p q hsub hqt hqs hread hcp hcip
  have htailq : G.tail L ⊆ q.source := by
    rintro x ⟨z,hz,rfl⟩
    rw [hqs]
    exact ⟨z,by rw [hps]; exact htail hz,rfl⟩
  have hU : ∀ x ∈ q.source, x ∈ G.source ∧ P < ‖G.horizontal x‖ := by
    rw [hqs]
    rintro x ⟨z,hz,rfl⟩
    rw [hps,hes] at hz
    exact ⟨(G.parameter z).2,by rw [G.horizontal_parameter]; exact hz.1⟩
  have hreadq : ∀ x ∈ q.source, q x = (e (G.horizontal x))⁻¹ := by
    intro x hx
    exact (G.lift_chart_eq_horizontal F p q hread (hU x hx).1).trans (hp (G.horizontal x))
  have hecont : ContinuousOn e {z : ℂ | G.radius < ‖z‖} := by
    have heq : (e : ℂ → ℂ) = graphHorizontalCoordinatePair u := funext he
    rw [heq]
    intro x hx
    exact (Complex.equivRealProdCLM.symm.continuousAt.comp
      (Complex.reCLM.continuous.continuousAt.prodMk (hdu x hx).continuousAt)).continuousWithinAt
  have hlim : Tendsto q (nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous))
      (𝓝[≠] (0 : ℂ)) := by
    have hi := tendsto_inv₀_cobounded'.comp (G.native_end_perturbed_horizontal_tendsto F e hb)
    apply hi.congr'
    filter_upwards [G.source_mem_nativeSourceEndFilter F.contMDiff_two.continuous] with x hx
    exact ((G.lift_chart_eq_horizontal F p q hread hx).trans (hp (G.horizontal x))).symm
  have hn : ∀ x ∈ p.source, p x ≠ 0 := by
    intro x hx
    have hh := p.map_source hx
    rw [hpt] at hh
    exact hh.1
  let a : ℂ → ℝ := fun z ↦ ‖p z‖^4 * graphHorizontalConformalFactor G.height z
  have ha : ContDiffOn ℝ ∞ a p.source :=
    ((hcp.norm ℝ hn).pow 4).mul
      ((graphHorizontalConformalFactor_contDiffOn_infty (isOpen_complexExterior G.radius) G.height_smooth).mono hsub)
  have hplanar : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, z.1 ∈ p.source →
      0 < a z.1 ∧ ∀ v w : ℂ, inner ℝ (fderiv ℝ p z.1 v) (fderiv ℝ p z.1 w) =
        a z.1 * pullbackInner F (G.parameter z : M)
          (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 v)
          (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 w) := by
    intro z hz
    have hzE : z.1 ∈ e.source := by rwa [← hps]
    have henz : 0 < ‖e z.1‖ := hQ.trans (by
      have hh := e.map_source hzE
      rw [het] at hh
      exact hh)
    refine ⟨mul_pos (pow_pos (norm_pos_iff.mpr (hn z.1 hz)) 4)
      (graphHorizontalConformalFactor_pos _ _),?_⟩
    intro v w
    have heq : (p : ℂ → ℂ) = fun x ↦ (e x)⁻¹ := funext hp
    rw [heq,complex_reciprocal_inner_fderiv
      ((hce.contDiffAt (e.open_source.mem_nhds hzE)).differentiableAt (by simp))
      (norm_pos_iff.mp henz),hm z hzE v w]
    dsimp only [a]
    rw [hp,norm_inv]
    ring
  obtain ⟨μ,hμ,hμpos,hμmetric⟩ := S.lift_chart_metric_density F G p q hqs hread hq hqi a ha hplanar
  refine ⟨q,μ,Q,L,hQ,hqt.trans hpt,hq,hqi,htailq,fun x hx ↦ (hU x hx).1,
    hμ,hμpos,hμmetric,?_⟩
  intro α l z
  constructor
  · intro hz
    exact ⟨hz.eventually (Filter.mem_of_superset
      (G.tail_mem_nativeSourceEndFilter F.contMDiff_two.continuous L) htailq),hlim.comp hz⟩
  · rintro ⟨hz,hqz⟩
    exact G.native_end_of_conformal_puncture F e q P hPG hecont q.source hU hreadq z hz hqz

open CompactComplementEnds SourceEndNeighborhoods
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap

/-- The SAME disjoint smooth finite chart family retains its constructed
positive smooth densities and full original induced-metric identity. -/
theorem ArticleExteriorMinimalSurface.finite_regular_tail_metric_family_exists
    (S : ArticleExteriorMinimalSurface F) {J : Type*} [Fintype J]
    (G : J → RegularGraphEndPresentation F.toFun)
    (hends : Function.Injective (fun j ↦ (G j).sourceEnd F.contMDiff_two.continuous))
    (A : J → ℝ) (hA : ∀ j, (G j).radius < A j) (K0 : Set M) (hK0 : IsCompact K0)
    (hcover : K0 ∪ ⋃ j, (G j).tail (A j) = univ) :
    ∃ p : J → OpenPartialHomeomorph M ℂ, ∃ μ : J → ℂ → ℝ, ∃ R L : J → ℝ,
      ∃ geom : StandingEndGeometry p R,
      (∀ j, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (p j) (p j).source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (p j).symm (p j).target) ∧
      (∀ j, ContDiffOn ℝ ∞ (μ j) (Metric.ball (0 : ℂ) (R j) \ {0}) ∧
        ∀ y ∈ Metric.ball (0 : ℂ) (R j) \ {0}, 0 < μ j y) ∧
      IsConformalPunctureMetric p (smoothPullbackContMDiffRiemannianMetric F S.geometry.smooth) μ ∧
      (∀ j, (G j).tail (L j) ⊆ (p j).source ∧ (p j).source ⊆ (G j).source) := by
  classical
  obtain ⟨K,hK⟩ := exists_common_compact_disjoint_neighborhoods
    (fun j ↦ (G j).sourceEnd F.contMDiff_two.continuous) hends
  have hc : ∀ j, ∃ e : OpenPartialHomeomorph M ℂ, ∃ μ : ℂ → ℝ, ∃ r L : ℝ,
      0 < r ∧ e.target = Metric.ball (0 : ℂ) r \ {0} ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e.symm e.target ∧
      (G j).tail L ⊆ e.source ∧ e.source ⊆ (G j).source ∧
      e.source ⊆ neighborhood ((G j).sourceEnd F.contMDiff_two.continuous) K ∧
      Tendsto e (nativeSourceEndFilter ((G j).sourceEnd F.contMDiff_two.continuous)) (𝓝[≠] (0 : ℂ)) ∧
      FinitePunctureHausdorff.PuncturesLieAtInfinity (fun _ : Unit ↦ e) (fun _ ↦ r) ∧
      ContDiffOn ℝ ∞ μ e.target ∧ (∀ y ∈ e.target, 0 < μ y) ∧
      (∀ x ∈ e.source, ∀ V W : TangentSpace (𝓡∂ 2) x,
        pullbackInner F x V W = μ (e x) *
          inner ℝ (mvfderiv (𝓡∂ 2) e x V) (mvfderiv (𝓡∂ 2) e x W)) := by
    intro j
    obtain ⟨q,μ,Q,L,hQ,hqt,hq,hqi,htail,hsub,hμ,hμpos,hmetric,hend⟩ := S.source_puncture_smooth_metric_end_equivalence_exists F (G j)
    let f := nativeSourceEndFilter ((G j).sourceEnd F.contMDiff_two.continuous)
    have hforward := (hend M f id).mp tendsto_id
    have hi := inverse_puncture_limit_of_path_equivalence q f (inv_pos.mpr hQ) hqt hend
    have hU : neighborhood ((G j).sourceEnd F.contMDiff_two.continuous) K ∈ f :=
      ⟨K,subset_rfl⟩
    obtain ⟨e,r,T,hr,het,he,hei,hetail,hesub,heq⟩ :=
      (G j).shrink_puncture_into_native_neighborhood F q (inv_pos.mpr hQ) hqt hq hqi
        hforward.1 hforward.2 hi _ hU
    have hball : e.target = Metric.ball (0 : ℂ) r \ {0} := by
      rw [het]
      ext w
      simp only [mem_ofPred_eq,Set.mem_sdiff,Metric.mem_ball,dist_zero_right,mem_singleton_iff]
      exact and_comm
    have htsub : e.target ⊆ q.target := by
      intro w hw
      have hh := q.map_source (hesub (e.map_target hw)).1
      change (q : M → ℂ) (e.symm w) ∈ q.target at hh
      rw [← heq,e.right_inv hw] at hh
      exact hh
    refine ⟨e,μ,r,T,hr,hball,he,hei,hetail,fun x hx ↦ hsub (hesub hx).1,
      fun x hx ↦ (hesub hx).2,?_,?_,hμ.mono htsub,fun y hy ↦ hμpos y (htsub hy),?_⟩
    · rw [heq]
      exact hforward.2
    · intro x k
      have hinf := (G j).puncture_lies_at_infinity F q (inv_pos.mpr hQ) hqt hi
      obtain ⟨δ,hδ,hδR,U,hUopen,hxU,haway⟩ := hinf x ()
      let d := min δ (r/2)
      refine ⟨d,lt_min hδ (by positivity),(min_le_right _ _).trans_lt (by linarith),
        U,hUopen,hxU,?_⟩
      intro y hy hys
      change d ≤ ‖e y‖
      rw [heq]
      exact (min_le_left _ _).trans (haway y hy (hesub hys).1)
    · intro x hx V W
      rw [heq]
      exact hmetric x (hesub hx).1 V W
  choose p μ R L hR ht hp hpi htail hsource hneigh hlim hinf hμ hμpos hmetric using hc
  have hd : ∀ {i j : J}, i ≠ j → Disjoint (p i).source (p j).source := by
    intro i j hij
    exact (hK hij).mono (hneigh i) (hneigh j)
  have hall : FinitePunctureHausdorff.PuncturesLieAtInfinity p R := fun x j ↦ hinf j x ()
  let geom := standingEndGeometry_of_regular_tail_cover F G A hA K0 hK0 hcover p R L
    hR ht hd htail hsource hlim hall
  refine ⟨p,μ,R,L,geom,fun j ↦ ⟨hp j,hpi j⟩,?_,?_,fun j ↦ ⟨htail j,hsource j⟩⟩
  · intro j
    constructor
    · rw [← ht j]
      exact hμ j
    · intro y hy
      exact hμpos j y (by rwa [ht j])
  · intro j x hx V W
    exact hmetric j x hx V W


open FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
open FinitePunctureCutoffFamily FinitePunctureGlobalConformalMultiplier


end SteklovLean.Realization.Finite


