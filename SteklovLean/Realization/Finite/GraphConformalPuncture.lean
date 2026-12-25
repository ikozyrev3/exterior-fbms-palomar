module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.HigherCodimensionImmersionCoordinates
public import SteklovLean.HuberOssermanConformalMetric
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


/-- Reciprocal composition scales the true differential inner product,
without any conformality hypothesis on the original map. -/
theorem complex_reciprocal_inner_fderiv {e : ℂ → ℂ} {x : ℂ}
    (he : DifferentiableAt ℝ e x) (hx : e x ≠ 0) (v w : ℂ) :
    inner ℝ (fderiv ℝ (fun z ↦ (e z)⁻¹) x v) (fderiv ℝ (fun z ↦ (e z)⁻¹) x w) =
      (‖e x‖⁻¹)^4*inner ℝ (fderiv ℝ e x v) (fderiv ℝ e x w) := by
  have hi := (hasDerivAt_inv hx).hasFDerivAt.restrictScalars ℝ
  have hp := hi.comp x he.hasFDerivAt
  change HasFDerivAt (fun z ↦ (e z)⁻¹) _ x at hp
  rw [hp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hm := conformalFactorAt_inner_eq_mul_inner'
    (HuberOssermanBridge.conformalAt_reciprocal _ hx) (fderiv ℝ e x v) (fderiv ℝ e x w)
  rw [HuberOssermanConformal.conformalFactorAt_reciprocal_eq_inv_norm_four hx] at hm
  rw [hi.fderiv] at hm
  exact hm

/-- Lift an actual planar chart through the ORIGINAL source homeomorphism.
Its source is the literal image of the planar source, not an end field. -/
theorem RegularGraphEndPresentation.lift_planar_chart
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X) (p : OpenPartialHomeomorph ℂ ℂ)
    (hsub : p.source ⊆ {z : ℂ | G.radius < ‖z‖}) :
    ∃ q : OpenPartialHomeomorph M ℂ, q.target = p.target ∧
      q.source = (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) ''
        {z | z.1 ∈ p.source} ∧
      ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1 := by
  let V : TopologicalSpace.Opens ℂ := ⟨{z : ℂ | G.radius < ‖z‖},isOpen_complexExterior G.radius⟩
  let p' : OpenPartialHomeomorph V ℂ := p.subtypeRestr (s := V) (complexExterior_nonempty G.radius)
  let f : V → M := fun z ↦ (G.parameter z : M)
  have hf : Topology.IsOpenEmbedding f := G.source_open.isOpenEmbedding_subtypeVal.comp G.parameter.isOpenEmbedding
  let q := p'.lift_openEmbedding hf
  have ht : p'.target = p.target := by
    apply Set.Subset.antisymm (p.subtypeRestr_target_subset (s := V) (complexExterior_nonempty G.radius))
    intro y hy
    let x : V := ⟨p.symm y,hsub (p.map_target hy)⟩
    have hx : x.1 ∈ p.source := p.map_target hy
    have hh : p x.1 ∈ p'.target := p.map_subtype_source (s := V) (complexExterior_nonempty G.radius) hx
    change p (p.symm y) ∈ p'.target at hh
    rwa [p.right_inv hy] at hh
  refine ⟨q,?_,?_,?_⟩
  · exact ht
  · change f '' p'.source = _
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    rfl
  · intro z
    change (p'.lift_openEmbedding hf) (f z) = p z.1
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite


