module

public import SteklovLean.Realization.Finite.GraphConformalPair

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric

/-- The actual positive conformal factor is infinitely smooth on the
original smooth graph domain. -/
theorem graphHorizontalConformalFactor_contDiffOn_infty {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (graphHorizontalConformalFactor f) s := by
  have hb := (hf.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := Complex.I))
  exact (contDiffOn_const.add (hb.pow 2)).div
    ((heightGraphAreaDensity_contDiffOn hs hf).pow 2)
    (fun z _ ↦ pow_ne_zero 2 (ne_of_gt (heightGraphAreaDensity_pos f z)))

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Differential of the genuine lifted chart on the ACTUAL original
coordinate tangent vectors. The local reading is derived from the graph parameter. -/
theorem RegularGraphEndPresentation.lift_chart_coordinate_differential
    (G : RegularGraphEndPresentation F.toFun) (p : OpenPartialHomeomorph ℂ ℂ)
    (q : OpenPartialHomeomorph M ℂ)
    (hread : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}})
    (hq : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q (G.parameter z : M)) (v : ℂ) :
    mvfderiv (𝓡∂ 2) q (G.parameter z : M)
      (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 v) = fderiv ℝ p z.1 v := by
  have hq' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q (G.parameterExtension z.1) := by
    rwa [G.parameterExtension_at]
  have hchain : mvfderiv 𝓘(ℝ, ℂ) (q ∘ G.parameterExtension) z.1 =
      (mvfderiv (𝓡∂ 2) q (G.parameterExtension z.1)).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) G.parameterExtension z.1) := by
    unfold mvfderiv
    exact mfderiv_comp z.1 hq'
      ((G.parameterExtension_contMDiffAt F.isImmersion z).mdifferentiableAt (by norm_num))
  rw [G.parameterExtension_at] at hchain
  have hg : (q ∘ G.parameterExtension) =ᶠ[𝓝 z.1] p := by
    filter_upwards [(isOpen_complexExterior G.radius).mem_nhds z.2] with w hw
    change q (G.parameterExtension w) = p w
    rw [G.parameterExtension_eq hw]
    exact hread ⟨w,hw⟩
  rw [G.sourceCoordinateParameter_fderiv_eq F z]
  change ((mvfderiv (𝓡∂ 2) q (G.parameter z : M)).comp
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) G.parameterExtension z.1)) v = _
  rw [← hchain]
  simpa only [mvfderiv,mfderiv_eq_fderiv] using!
    congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hg.fderiv_eq

/-- Coordinate-vector equality implies the FULL original source tensor
identity because the actual coordinate differential is proved bijective. -/
theorem RegularGraphEndPresentation.lift_chart_full_tensor
    (G : RegularGraphEndPresentation F.toFun) (p : OpenPartialHomeomorph ℂ ℂ)
    (q : OpenPartialHomeomorph M ℂ)
    (hread : ∀ z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}, q (G.parameter z : M) = p z.1)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}})
    (hq : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) q (G.parameter z : M)) (k : ℝ)
    (hm : ∀ v w : ℂ, inner ℝ (fderiv ℝ p z.1 v) (fderiv ℝ p z.1 w) =
      k * pullbackInner F (G.parameter z : M)
        (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 v)
        (fderiv ℝ (G.sourceCoordinateParameter (I := (𝓡∂ 2)) z) z.1 w))
    (V W : TangentSpace (𝓡∂ 2) (G.parameter z : M)) :
    inner ℝ (mvfderiv (𝓡∂ 2) q (G.parameter z : M) V)
      (mvfderiv (𝓡∂ 2) q (G.parameter z : M) W) = k * pullbackInner F (G.parameter z : M) V W := by
  obtain ⟨v,hv⟩ := (G.sourceCoordinateParameter_fderiv_bijective F z).surjective V
  obtain ⟨w,hw⟩ := (G.sourceCoordinateParameter_fderiv_bijective F z).surjective W
  rw [← hv,← hw,G.lift_chart_coordinate_differential F p q hread z hq v,
    G.lift_chart_coordinate_differential F p q hread z hq w]
  exact hm v w


end SteklovLean.Realization.Finite


