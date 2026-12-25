module

public import SteklovLean.Realization.Finite.GraphHeightSecondGeometry
public import SteklovLean.Realization.Finite.SourceGraphInteriorGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

/-! Actual original graph parameters in the SAME original source chart.
Every derivative is restricted to a genuine original open exterior germ;
assigned values outside that exterior are not differentiated. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite

variable {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}

/-- The original chart written on the ambient complex parameter carrier.
Its outside values are supplied only by the existing partial inverse. -/
def RegularGraphEndPresentation.parameterExtension
    (G : RegularGraphEndPresentation X) (w : ℂ) : M := by
  letI := complexExteriorChartedSpace G.radius
  exact (G.parameter ((complexExteriorSubtypePartialDiffeomorph_two G.radius).symm w) : M)

theorem RegularGraphEndPresentation.parameterExtension_eq
    (G : RegularGraphEndPresentation X) {w : ℂ} (hw : G.radius < ‖w‖) :
    G.parameterExtension w = (G.parameter ⟨w,hw⟩ : M) := by
  letI := complexExteriorChartedSpace G.radius
  have hq : (complexExteriorSubtypePartialDiffeomorph_two G.radius).symm w =
      (⟨w,hw⟩ : {z : ℂ // z ∈ {q : ℂ | G.radius < ‖q‖}}) :=
    by
      simpa using! (complexExteriorSubtypePartialDiffeomorph_two G.radius).left_inv
        (Set.mem_univ (⟨w,hw⟩ : {z : ℂ // z ∈ {q : ℂ | G.radius < ‖q‖}}))
  exact congrArg (fun q ↦ (G.parameter q : M)) hq

theorem RegularGraphEndPresentation.parameterExtension_at
    (G : RegularGraphEndPresentation X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    G.parameterExtension z.1 = (G.parameter z : M) := G.parameterExtension_eq z.2

theorem RegularGraphEndPresentation.parameterExtension_position_germ
    (G : RegularGraphEndPresentation X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    (X ∘ G.parameterExtension) =ᶠ[𝓝 z.1]
      (fun w ↦ G.frame.symm (horizontalEndGraphPoint G.height w)) := by
  filter_upwards [(isOpen_complexExterior G.radius).mem_nhds z.2] with w hw
  change X (G.parameterExtension w) = _
  rw [G.parameterExtension_eq hw]
  exact G.position ⟨w,hw⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Local C2 regularity is DERIVED by composing the original chart with
the smooth partial inverse of the ORIGINAL open exterior inclusion. -/
theorem RegularGraphEndPresentation.parameterExtension_contMDiffAt
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    ContMDiffAt 𝓘(ℝ, ℂ) I 2 G.parameterExtension z.1 := by
  letI := complexExteriorChartedSpace G.radius
  let b := complexExteriorSubtypePartialDiffeomorph_two G.radius
  have hb : z.1 ∈ b.target := ⟨z,Set.mem_univ _,rfl⟩
  have hbd := (b.symm.isLocalDiffeomorphAt _ _ _ hb).contMDiffAt
  exact (G.parameter_contMDiff_two hX (b.symm z.1)).comp z.1 hbd

theorem RegularGraphEndPresentation.parameterExtension_isLocalDiffeomorphAt
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I 2 G.parameterExtension z.1 := by
  letI := complexExteriorChartedSpace G.radius
  let b := complexExteriorSubtypePartialDiffeomorph_two G.radius
  have hb : z.1 ∈ b.target := ⟨z,Set.mem_univ _,rfl⟩
  exact (b.symm.isLocalDiffeomorphAt _ _ _ hb).comp I M
    (G.parameter_isLocalDiffeomorph_two hX (b.symm z.1))

/-- The ORIGINAL graph parameter in the fixed ORIGINAL source coordinates. -/
def RegularGraphEndPresentation.sourceCoordinateParameter
    (G : RegularGraphEndPresentation X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (w : ℂ) : E :=
  extChartAt I (G.parameter z : M) (G.parameterExtension w)

theorem RegularGraphEndPresentation.sourceCoordinateParameter_at
    (G : RegularGraphEndPresentation X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    G.sourceCoordinateParameter (I := I) z z.1 =
      extChartAt I (G.parameter z : M) (G.parameter z : M) := by
  rw [RegularGraphEndPresentation.sourceCoordinateParameter, G.parameterExtension_at]


variable [IsManifold I ∞ M]

/-- C2 regularity of the ACTUAL original graph parameter in the SAME
fixed original source chart, obtained by composing genuine smooth maps. -/
theorem RegularGraphEndPresentation.sourceCoordinateParameter_contDiffAt
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    ContDiffAt ℝ 2 (G.sourceCoordinateParameter (I := I) z) z.1 := by
  have hc : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I (G.parameter z : M))
      (G.parameterExtension z.1) := by
    rw [G.parameterExtension_at]
    exact contMDiffAt_extChartAt
  exact (hc.comp z.1 (G.parameterExtension_contMDiffAt hX z)).contDiffAt

variable (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I)

/-- EXACT local composition with the ORIGINAL immersion representative.
The source chart inverse cancels only on its proved actual neighborhood. -/
theorem RegularGraphEndPresentation.sourceCoordinateParameter_position_germ
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M) ∘
      G.sourceCoordinateParameter (I := I) z) =ᶠ[𝓝 z.1]
      (fun w ↦ G.frame.symm (horizontalEndGraphPoint G.height w)) := by
  have hm : ∀ᶠ w in 𝓝 z.1, G.parameterExtension w ∈ (extChartAt I (G.parameter z : M)).source := by
    apply (G.parameterExtension_contMDiffAt F.isImmersion z).continuousAt.eventually
    rw [G.parameterExtension_at]
    exact extChartAt_source_mem_nhds (I := I) (G.parameter z : M)
  filter_upwards [hm,G.parameterExtension_position_germ z] with w hw hpos
  change F.toFun ((extChartAt I (G.parameter z : M)).symm
    ((extChartAt I (G.parameter z : M)) (G.parameterExtension w))) = _
  rw [(extChartAt I (G.parameter z : M)).left_inv hw]
  exact hpos

variable [FiniteDimensional ℝ E]

/-- The ORIGINAL source second form on the ACTUAL graph-coordinate
vectors equals projection of the second derivative of the SAME original
physical graph. Neither composition nor tensor equality is supplied. -/
theorem RegularGraphEndPresentation.pointwiseSecondForm_eq_physicalSecond
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v w : ℂ) :
    HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalFormRaw F
      (G.parameter z : M) (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 v)
        (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 w) =
    HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M)
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun q ↦ G.frame.symm (horizontalEndGraphPoint G.height q)) y v) z.1 w) := by
  have hc := G.pointwiseSecondForm_coordinate_parameter F z
    (G.sourceCoordinateParameter_contDiffAt F.isImmersion z) (G.sourceCoordinateParameter_at z) v w
  have hg := G.sourceCoordinateParameter_position_germ F z
  have hd : (fun y ↦ fderiv ℝ
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M) ∘
        G.sourceCoordinateParameter (I := I) z) y v) =ᶠ[𝓝 z.1]
      (fun y ↦ fderiv ℝ (fun q ↦ G.frame.symm (horizontalEndGraphPoint G.height q)) y v) := by
    filter_upwards [hg.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : ℂ →L[ℝ] ExteriorAmbient ↦ L v) hy
  exact hc.trans (congrArg (HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M))
    (congrArg (fun L : ℂ →L[ℝ] ExteriorAmbient ↦ L w) hd.fderiv_eq))


/-- Actual original normal projection preserves contraction against the
DERIVED physical graph normal. Orthogonality to the source tangent space
is obtained from its proved EXACT graph tangent-image equality. -/
theorem RegularGraphEndPresentation.normalComponent_physical_normal_inner
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (q : ExteriorAmbient) :
    inner ℝ (G.physicalGraphUnitNormal z.1)
      (HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M) q) =
      inner ℝ (G.physicalGraphUnitNormal z.1) q := by
  have ht := HigherCodimensionImmersionNormalProjection.tangentComponent_mem F (G.parameter z : M) q
  change HigherCodimensionImmersionNormalProjection.tangentComponent F (G.parameter z : M) q ∈
    Set.range (mvfderiv I F.toFun (G.parameter z : M)) at ht
  rw [← G.tangentPlaneProjection_range_eq_source_tangent F.isImmersion z,
    tangentPlaneProjection_range (G.physicalGraphUnitNormal_unit z.1)] at ht
  change inner ℝ (G.physicalGraphUnitNormal z.1)
    (HigherCodimensionImmersionNormalProjection.tangentComponent F (G.parameter z : M) q) = 0 at ht
  have hh := congrArg (fun a ↦ inner ℝ (G.physicalGraphUnitNormal z.1) a)
    (HigherCodimensionImmersionNormalProjection.tangentComponent_add_normalComponent F (G.parameter z : M) q)
  simpa only [inner_add_right,ht,zero_add] using hh

/-- The ORIGINAL source scalar second-form coefficients on the ACTUAL
graph-coordinate vectors are precisely the original height Hessian over
the true raw-normal length. This closes source second-form coefficient
transport, without assuming minimality or a prescribed scalar form. -/
theorem RegularGraphEndPresentation.sourceSecondForm_height_coefficient
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v w : ℂ) :
    inner ℝ (G.physicalGraphUnitNormal z.1)
      (HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalFormRaw F
        (G.parameter z : M) (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 v)
          (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 w)) =
      (fderiv ℝ (fun y ↦ fderiv ℝ G.height y v) z.1 w) /
        ‖heightGraphNormal (fderiv ℝ G.height z.1)‖ := by
  rw [G.pointwiseSecondForm_eq_physicalSecond F z v w,
    G.normalComponent_physical_normal_inner F z]
  exact rigidHeightGraph_normal_secondDerivative G.frame (isOpen_complexExterior G.radius)
    G.height_smooth z.2 v w


/-- The derivative of the actual original coordinate parameter is the
actual manifold differential of the original parameter extension. -/
theorem RegularGraphEndPresentation.sourceCoordinateParameter_fderiv_eq
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 =
      mfderiv 𝓘(ℝ, ℂ) I G.parameterExtension z.1 := by
  have hc : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (G.parameter z : M))
      (G.parameterExtension z.1) := by
    rw [G.parameterExtension_at]
    exact (contMDiffAt_extChartAt (n := 2)).mdifferentiableAt (by norm_num)
  have hh := mfderiv_comp z.1 hc
    ((G.parameterExtension_contMDiffAt F.isImmersion z).mdifferentiableAt (by norm_num))
  rw [G.parameterExtension_at] at hh
  simpa only [RegularGraphEndPresentation.sourceCoordinateParameter, mfderiv_eq_fderiv,
    mfderiv_extChartAt_self, ContinuousLinearMap.id_comp] using! hh

/-- The TRUE graph-coordinate tangent map is bijective on the original
source tangent space; this is derived from its actual local diffeomorphism. -/
theorem RegularGraphEndPresentation.sourceCoordinateParameter_fderiv_bijective
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    Function.Bijective (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1) := by
  rw [G.sourceCoordinateParameter_fderiv_eq F z]
  exact ((G.parameterExtension_isLocalDiffeomorphAt F.isImmersion z).mfderivToContinuousLinearEquiv
    (by norm_num)).bijective

/-- The ORIGINAL immersion differential of an actual coordinate tangent
vector is the derivative of the SAME original physical rigid graph. -/
theorem RegularGraphEndPresentation.ambientDifferential_coordinate_vector
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v : ℂ) :
    HigherCodimensionImmersionInducedMetric.ambientDifferential F (G.parameter z : M)
      (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 v) =
    fderiv ℝ (fun q ↦ G.frame.symm (horizontalEndGraphPoint G.height q)) z.1 v := by
  have hd := (G.parameterExtension_contMDiffAt F.isImmersion z).mdifferentiableAt (by norm_num)
  have hF : MDifferentiableAt I 𝓘(ℝ, ExteriorAmbient) F.toFun (G.parameterExtension z.1) :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  have hchain : mvfderiv 𝓘(ℝ, ℂ) (F.toFun ∘ G.parameterExtension) z.1 =
      (mvfderiv I F.toFun (G.parameter z : M)).comp
        (mfderiv 𝓘(ℝ, ℂ) I G.parameterExtension z.1) := by
    unfold mvfderiv
    rw [mfderiv_comp z.1 hF hd, G.parameterExtension_at]
    rfl
  rw [G.sourceCoordinateParameter_fderiv_eq F z]
  change ((mvfderiv I F.toFun (G.parameter z : M)).comp
    (mfderiv 𝓘(ℝ, ℂ) I G.parameterExtension z.1)) v = _
  rw [← hchain]
  have hg := congrArg (fun L : ℂ →L[ℝ] ExteriorAmbient ↦ L v)
    (G.parameterExtension_position_germ z).fderiv_eq
  simpa only [mvfderiv,mfderiv_eq_fderiv] using! hg

/-- The metric on the ORIGINAL SOURCE tangent vectors is exactly the true
original height Gram metric, without a metric-equality premise. -/
theorem RegularGraphEndPresentation.pullbackInner_coordinate_vectors
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v w : ℂ) :
    HigherCodimensionImmersionPullbackMetric.pullbackInner F (G.parameter z : M)
      (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 v)
      (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 w) =
      inner ℝ v w + fderiv ℝ G.height z.1 v * fderiv ℝ G.height z.1 w := by
  change inner ℝ
    (HigherCodimensionImmersionInducedMetric.ambientDifferential F (G.parameter z : M)
      (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 v))
    (HigherCodimensionImmersionInducedMetric.ambientDifferential F (G.parameter z : M)
      (fderiv ℝ (G.sourceCoordinateParameter (I := I) z) z.1 w)) = _
  rw [G.ambientDifferential_coordinate_vector F z v, G.ambientDifferential_coordinate_vector F z w]
  exact rigidHeightGraph_metric G.frame ((G.height_smooth.contDiffAt
    ((isOpen_complexExterior G.radius).mem_nhds z.2)).differentiableAt (by simp)) v w

end SteklovLean.Realization.Finite


