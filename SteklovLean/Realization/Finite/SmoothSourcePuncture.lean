module

public import SteklovLean.Realization.Finite.IntrinsicOrientedNormal
public import SteklovLean.Realization.Finite.SourceGraphInteriorGeometry
public import SteklovLean.Realization.Finite.SourcePunctureSmooth
public import SteklovLean.SmoothInverseFromDifferentiable

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Upgrade the SAME original inverse in actual manifold charts. No smooth
immersion normal form or new inverse is assumed. -/
theorem open_chart_inverse_contMDiffAt_infty
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) 2 c.symm c.target)
    {p : M} (hp : p ∈ c.source) (hint : (𝓡∂ 2).IsInteriorPoint p) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ c.symm (c p) := by
  let q := extChartAt (𝓡∂ 2) p
  let y := c p
  let z := q p
  let a := c ∘ q.symm
  let b := q ∘ c.symm
  have hy : y ∈ c.target := c.map_source hp
  have hinv : c.symm y = p := c.left_inv hp
  have hqinv : q.symm z = p := q.left_inv (mem_extChartAt_source p)
  have haz : a z = y := by simp only [a,Function.comp_apply,hqinv,y]
  have hrange : range (𝓡∂ 2) ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hint
  have ha : ContDiffAt ℝ ∞ a z := by
    have h := (contMDiffAt_iff.mp (hc.contMDiffAt (c.open_source.mem_nhds hp))).2
    change ContDiffWithinAt ℝ ∞ (c ∘ q.symm) (range (𝓡∂ 2)) z at h
    exact h.contDiffAt hrange
  have hcinv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) 2 c.symm y :=
    hci.contMDiffAt (c.open_target.mem_nhds hy)
  have hq : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 q p :=
    (contMDiffOn_extChartAt (I := (𝓡∂ 2)) (x := p)).contMDiffAt
      (chart_source_mem_nhds (EuclideanHalfSpace 2) p)
  have hb : ContDiffAt ℝ 2 b y := by
    have hq' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 q (c.symm y) := by
      rwa [hinv]
    exact (hq'.comp y hcinv).contDiffAt
  have htarget : q.target ∈ 𝓝 z := by
    have h := extChartAt_target_mem_nhdsWithin (I := (𝓡∂ 2)) p
    rwa [nhdsWithin_eq_nhds.mpr hrange] at h
  have hqsource : q.symm ⁻¹' c.source ∈ 𝓝 z := by
    apply (continuousAt_extChartAt_symm p).preimage_mem_nhds
    rw [hqinv]
    exact c.open_source.mem_nhds hp
  have hleft : b ∘ a =ᶠ[𝓝 z] id := by
    filter_upwards [htarget,hqsource] with w hw hs
    change q (c.symm (c (q.symm w))) = w
    rw [c.left_inv hs]
    exact q.right_inv hw
  have hcartsource : c.symm ⁻¹' q.source ∈ 𝓝 y := by
    apply hcinv.continuousAt.preimage_mem_nhds
    rw [hinv]
    exact extChartAt_source_mem_nhds p
  have hright : a ∘ b =ᶠ[𝓝 y] id := by
    filter_upwards [c.open_target.mem_nhds hy,hcartsource] with w hw hs
    change c (q.symm (q (c.symm w))) = w
    rw [q.left_inv hs]
    exact c.right_inv hw
  have hsmooth : ContDiffAt ℝ ∞ b y := by
    have h := SmoothInverseFromDifferentiable.contDiffAt_inverse_of_eventuallyEq a b (by simp)
      ha (ha.differentiableAt (by simp)) (by rw [haz]; exact hb.differentiableAt (by norm_num))
      hleft (by rw [haz]; exact hright)
    rwa [haz] at h
  apply contMDiffAt_iff.mpr
  refine ⟨hcinv.continuousAt,?_⟩
  rw [hinv]
  simpa only [b,q,y,mfld_simps,chartAt_self_eq] using
    (hsmooth.contDiffWithinAt (s := Set.univ))

theorem open_chart_inverse_contMDiffOn_infty
    (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) 2 c.symm c.target)
    (hint : c.source ⊆ (𝓡∂ 2).interior M) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ c.symm c.target := by
  intro y hy
  have h := open_chart_inverse_contMDiffAt_infty c hc hci (c.map_target hy) (hint (c.map_target hy))
  rw [c.right_inv hy] at h
  exact h.contMDiffWithinAt


open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- The article already requires a SMOOTH original immersion. Its actual
horizontal projection is smooth in the original source atlas. -/
theorem ArticleExteriorMinimalSurface.horizontal_contMDiff_infty
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ G.horizontal := by
  let B : ExteriorAmbient →L[ℝ] ℂ :=
    ⟨graphPlaneProjectionLinear,graphPlaneProjectionLinear.continuous_of_finiteDimensional⟩
  exact B.contDiff.contMDiff.comp
    (G.frame.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff.comp S.geometry.smooth)

/-- Both maps of the lifted chart are infinitely smooth on the ORIGINAL
carrier, using the article's defining immersion smoothness and the proved C2 inverse. -/
theorem ArticleExteriorMinimalSurface.lift_chart_contMDiff_infty
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (p : OpenPartialHomeomorph ℂ ℂ) (q : OpenPartialHomeomorph M ℂ)
    (hsub : p.source ⊆ {z : ℂ | G.radius < ‖z‖}) (hqt : q.target = p.target)
    (hqs : q.source = (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) ''
      {z | z.1 ∈ p.source})
    (hread : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1)
    (hp : ContDiffOn ℝ ∞ p p.source) (hpi : ContDiffOn ℝ ∞ p.symm p.target) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ q q.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ q.symm q.target := by
  have hqsub : q.source ⊆ G.source := by
    rw [hqs]
    rintro x ⟨z,_,rfl⟩
    exact (G.parameter z).2
  have hmap : MapsTo G.horizontal q.source p.source := by
    rw [hqs]
    rintro x ⟨z,hz,rfl⟩
    rwa [G.horizontal_parameter]
  have heq := G.lift_chart_eq_horizontal F p q hread
  have hq : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ q q.source := by
    intro x hx
    have hcp := hp.contDiffAt (p.open_source.mem_nhds (hmap hx))
    have hh := hcp.contMDiffAt.comp x (S.horizontal_contMDiff_infty F G x)
    have he : q =ᶠ[𝓝 x] (fun x ↦ p (G.horizontal x)) := by
      filter_upwards [G.source_open.mem_nhds (hqsub hx)] with y hy
      exact heq hy
    exact (hh.congr_of_eventuallyEq he).contMDiffWithinAt
  have hqi := (G.lift_chart_contMDiff_two F p q hsub hqt hqs hread
    (hp.of_le (by norm_num)) (hpi.of_le (by norm_num))).2
  exact ⟨hq,open_chart_inverse_contMDiffOn_infty q hq hqi
    (fun x hx ↦ G.source_subset_interior F.isImmersion (hqsub hx))⟩


end SteklovLean.Realization.Finite


