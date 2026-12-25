module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.HigherCodimensionImmersionCoordinates
public import SteklovLean.Realization.Finite.SourceGraphChartSmoothness

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem RegularGraphEndPresentation.horizontal_contMDiff_two
    (G : RegularGraphEndPresentation F.toFun) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 G.horizontal := by
  let B : ExteriorAmbient →L[ℝ] ℂ :=
    ⟨graphPlaneProjectionLinear,graphPlaneProjectionLinear.continuous_of_finiteDimensional⟩
  exact B.contDiff.contMDiff.comp (G.frame.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff.comp F.contMDiff_two)

theorem RegularGraphEndPresentation.lift_chart_eq_horizontal
    (G : RegularGraphEndPresentation F.toFun) (p : OpenPartialHomeomorph ℂ ℂ)
    (q : OpenPartialHomeomorph M ℂ)
    (hread : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1) :
    EqOn q (fun x ↦ p (G.horizontal x)) G.source := by
  intro x hx
  let z := G.parameter.symm ⟨x,hx⟩
  have hz : (G.parameter z : M) = x := congrArg Subtype.val (G.parameter.apply_symm_apply ⟨x,hx⟩)
  rw [← hz,hread]
  change p z.1 = p (G.horizontal (G.parameter z : M))
  rw [G.horizontal_parameter]

theorem RegularGraphEndPresentation.lift_chart_ambient_inverse
    (G : RegularGraphEndPresentation F.toFun) (p : OpenPartialHomeomorph ℂ ℂ)
    (q : OpenPartialHomeomorph M ℂ) (hsub : p.source ⊆ {z : ℂ | G.radius < ‖z‖})
    (hqs : q.source = (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) ''
      {z | z.1 ∈ p.source})
    (hread : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1)
    {y : ℂ} (hy : y ∈ p.target) :
    G.frame (F.toFun (q.symm y)) = horizontalEndGraphPoint G.height (p.symm y) := by
  let z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} := ⟨p.symm y,hsub (p.map_target hy)⟩
  have hx : (G.parameter z : M) ∈ q.source := by rw [hqs]; exact ⟨z,p.map_target hy,rfl⟩
  have he : q (G.parameter z : M) = y := (hread z).trans (p.right_inv hy)
  have hi : q.symm y = (G.parameter z : M) := by rw [← he]; exact q.left_inv hx
  rw [hi]
  exact G.graph_eq z

/-- Actual C2 regularity of BOTH maps on the original source carrier is
reflected through the original immersion, not assumed on the lifted chart. -/
theorem RegularGraphEndPresentation.lift_chart_contMDiff_two
    (G : RegularGraphEndPresentation F.toFun) (p : OpenPartialHomeomorph ℂ ℂ)
    (q : OpenPartialHomeomorph M ℂ) (hsub : p.source ⊆ {z : ℂ | G.radius < ‖z‖})
    (hqt : q.target = p.target)
    (hqs : q.source = (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) ''
      {z | z.1 ∈ p.source})
    (hread : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1)
    (hp : ContDiffOn ℝ 2 p p.source) (hpi : ContDiffOn ℝ 2 p.symm p.target) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 q q.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) 2 q.symm q.target := by
  have hqsub : q.source ⊆ G.source := by
    rw [hqs]
    rintro x ⟨z,_,rfl⟩
    exact (G.parameter z).2
  have hmap : MapsTo G.horizontal q.source p.source := by
    rw [hqs]
    rintro x ⟨z,hz,rfl⟩
    rwa [G.horizontal_parameter]
  have heq := G.lift_chart_eq_horizontal F p q hread
  constructor
  · intro x hx
    have hcp := hp.contDiffAt (p.open_source.mem_nhds (hmap hx))
    have hh := hcp.contMDiffAt.comp x (G.horizontal_contMDiff_two F x)
    have he : q =ᶠ[𝓝 x] (fun x ↦ p (G.horizontal x)) := by
      filter_upwards [G.source_open.mem_nhds (hqsub hx)] with y hy
      exact heq hy
    exact (hh.congr_of_eventuallyEq he).contMDiffWithinAt
  · intro y hy
    have hy' : y ∈ p.target := by rwa [← hqt]
    have hpz : G.radius < ‖p.symm y‖ := hsub (p.map_target hy')
    let F0 : ImmersionCoordinates.C2Immersion (𝓡∂ 2) := ⟨F.toFun,F.isImmersion⟩
    have hImm := ImmersionEuclideanFrame.isImmersion_postcompose F0 G.frame
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.iff_comp_isImmersionAt (hImm.isImmersionAt (q.symm y))).mpr
    refine ⟨q.continuousOn_invFun.continuousAt (q.open_target.mem_nhds hy),?_⟩
    have hgraph := ((horizontalEndGraphPoint_contDiffOn G.height_smooth).contDiffAt
      ((isOpen_complexExterior G.radius).mem_nhds hpz)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
    have hcomp := (hgraph.comp y (hpi.contDiffAt (p.open_target.mem_nhds hy'))).contMDiffAt
    have he : ((G.frame ∘ F.toFun) ∘ q.symm) =ᶠ[𝓝 y]
        (fun w ↦ horizontalEndGraphPoint G.height (p.symm w)) := by
      filter_upwards [p.open_target.mem_nhds hy'] with w hw
      exact G.lift_chart_ambient_inverse F p q hsub hqs hread hw
    exact hcomp.congr_of_eventuallyEq he


end SteklovLean.Realization.Finite


