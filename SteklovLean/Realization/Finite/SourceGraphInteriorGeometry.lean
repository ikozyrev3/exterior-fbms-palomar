module

public import SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry
public import SteklovLean.Realization.Finite.SourceGraphChartSmoothness

@[expose] public section

/-! The original regular graph chart lies in the original source INTERIOR.
Its fixed-chart immersion representative has ordinary C2 derivatives;
these are derived from the actual original immersion, not prescribed data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite

/-- Ordinary second directional derivatives agree with both within
derivatives when the original set is a true neighborhood. -/
theorem secondWithinDerivative_eq_of_mem_nhds
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} {s : Set A} {x : A}
    (hf : ContDiffAt ℝ 2 f x) (hs : s ∈ 𝓝 x) (hu : UniqueDiffOn ℝ s) (v w : A) :
    fderivWithin ℝ (fun y ↦ fderivWithin ℝ f s y v) s x w =
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w := by
  have he : (fun y ↦ fderivWithin ℝ f s y v) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ f y v) := by
    filter_upwards [hs,hf.eventually (by norm_num)] with y hy hfy
    rw [fderivWithin_eq_fderiv (hu y hy) (hfy.differentiableAt (by norm_num))]
  rw [he.fderivWithin_eq_of_nhds]
  have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  exact congrArg (fun L : A →L[ℝ] B ↦ L w)
    (fderivWithin_eq_fderiv (hu x (mem_of_mem_nhds hs)) hd)

/-- Genuine second chain rule at C2 points, retaining the tangential
acceleration term before any normal projection is taken. -/
theorem secondDerivative_comp_at
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : B → C} {g : A → B} {x : A}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : A) :
    fderiv ℝ (fun y ↦ fderiv ℝ (f ∘ g) y v) x w =
      fderiv ℝ f (g x) (fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w) +
        fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x w) (fderiv ℝ g x v) := by
  have hgd := hg.differentiableAt (by norm_num)
  have he : (fun y ↦ fderiv ℝ (f ∘ g) y v) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ f (g y) (fderiv ℝ g y v)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.eventually (hf.eventually (by norm_num))] with y hgy hfy
    rw [fderiv_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))]
    rfl
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y v) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hh := (hDf.hasFDerivAt.comp x hgd.hasFDerivAt).clm_apply hDg.hasFDerivAt
  rw [he.fderiv_eq]
  simpa only [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] using! congrArg (fun L : A →L[ℝ] C ↦ L w) hh.fderiv

/-- The extra acceleration of a parameter change is killed by ACTUAL
normal projection, because it is in the original tangent image. -/
theorem projected_secondDerivative_comp_at
    {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : B → C} {g : A → B} {x : A}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (P : C →L[ℝ] D) (hP : P.comp (fderiv ℝ f (g x)) = 0) (v w : A) :
    P (fderiv ℝ (fun y ↦ fderiv ℝ (f ∘ g) y v) x w) =
      P (fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x w) (fderiv ℝ g x v)) := by
  rw [secondDerivative_comp_at hf hg, map_add]
  have hz := congrArg (fun L : B →L[ℝ] D ↦ L
    (fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w)) hP
  change P (fderiv ℝ f (g x) (fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w)) = 0 at hz
  rw [hz, zero_add]


theorem secondDerivative_slice_eq_at
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} {x : A}
    (hf : ContDiffAt ℝ 2 f x) (v w : A) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp [fderiv_clm_apply hD (differentiableAt_const v)]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] {X : M → ExteriorAmbient}

/-- A graph chart cannot meet the original surface boundary: its ACTUAL
local diffeomorphism carries interior points to interior points. -/
theorem RegularGraphEndPresentation.parameter_isInteriorPoint
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    I.IsInteriorPoint (G.parameter z : M) := by
  letI := complexExteriorChartedSpace G.radius
  letI := complexExterior_isManifold G.radius
  apply ((G.parameter_isLocalDiffeomorph_two hX z).isInteriorPoint_iff (by norm_num)).mp
  simp [ModelWithCorners.IsInteriorPoint]

theorem RegularGraphEndPresentation.source_subset_interior
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X) :
    G.source ⊆ I.interior M := by
  intro p hp
  obtain ⟨z,rfl⟩ := G.source_parameter p hp
  exact G.parameter_isInteriorPoint hX z

theorem RegularGraphEndPresentation.source_disjoint_boundary
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X) :
    Disjoint G.source (I.boundary M) := by
  rw [← I.compl_interior]
  exact Set.disjoint_compl_right_iff_subset.mpr (G.source_subset_interior hX)

/-- At the ORIGINAL source point, the full model-with-corners range is an
actual neighborhood, so ordinary differentiation is justified. -/
theorem RegularGraphEndPresentation.model_range_mem_nhds
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    Set.range I ∈ 𝓝 (extChartAt I (G.parameter z : M) (G.parameter z : M)) :=
  mem_interior_iff_mem_nhds.mp (G.parameter_isInteriorPoint hX z)

variable (F : HigherCodimensionImmersionCoordinates.C2Immersion 3 (M := M) I)

/-- Ordinary C2 regularity of the ORIGINAL fixed-chart immersion at an
actual regular-end point. The source representative is unchanged. -/
theorem RegularGraphEndPresentation.immersionInChart_contDiffAt
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    ContDiffAt ℝ 2
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M))
      (extChartAt I (G.parameter z : M) (G.parameter z : M)) :=
  (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart_contDiffWithinAt F
    (G.parameter z : M)).contDiffAt (G.model_range_mem_nhds F.isImmersion z)

/-- The original within differential equals the true ordinary derivative;
no boundary derivative or exterior extension is silently substituted. -/
theorem RegularGraphEndPresentation.immersionInChart_fderivWithin_eq
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    fderivWithin ℝ
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M))
      (Set.range I) (extChartAt I (G.parameter z : M) (G.parameter z : M)) =
    fderiv ℝ
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M))
      (extChartAt I (G.parameter z : M) (G.parameter z : M)) := by
  exact fderivWithin_eq_fderiv (I.uniqueDiffOn _ (mem_range_self _))
    ((G.immersionInChart_contDiffAt F z).differentiableAt (by norm_num))


/-- Both within derivatives in the actual source Gauss Hessian are the
ordinary Hessian of the SAME original fixed-chart immersion. -/
theorem RegularGraphEndPresentation.immersionInChart_secondWithinDerivative_eq
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v w : E) :
    fderivWithin ℝ (fun y ↦ fderivWithin ℝ
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M))
      (Set.range I) y v) (Set.range I) (extChartAt I (G.parameter z : M) (G.parameter z : M)) w =
    fderiv ℝ (fun y ↦ fderiv ℝ
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M)) y v)
      (extChartAt I (G.parameter z : M) (G.parameter z : M)) w :=
  secondWithinDerivative_eq_of_mem_nhds (G.immersionInChart_contDiffAt F z)
    (G.model_range_mem_nhds F.isImmersion z) I.uniqueDiffOn v w

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The ORIGINAL source pointwise normal second form is the normal
projection of its SAME ordinary fixed-chart Hessian at a graph-end point.
No source second-form identification is inserted as a field. -/
theorem RegularGraphEndPresentation.pointwiseSecondForm_eq_ordinaryHessian
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (v w : E) :
    HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalFormRaw F
      (G.parameter z : M) v w =
    HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M)
      (fderiv ℝ (fun y ↦ fderiv ℝ
        (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M)) y v)
        (extChartAt I (G.parameter z : M) (G.parameter z : M)) w) := by
  simp only [HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalFormRaw,
    HigherCodimensionImmersionGaussFormula.secondFundamentalForm, ContinuousLinearMap.comp_apply]
  rw [HigherCodimensionImmersionSecondFundamentalFormSymmetry.ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv]
  apply congrArg (HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M))
  simpa using! G.immersionInChart_secondWithinDerivative_eq F z v w


/-- The ORIGINAL normal projection kills the ordinary derivative of the
SAME fixed-chart immersion; the hypothesis needed in the second chain
rule is DERIVED from the actual source Gauss geometry. -/
theorem RegularGraphEndPresentation.normalComponent_comp_chart_fderiv_eq_zero
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    (HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M)).comp
      (fderiv ℝ (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F
        (G.parameter z : M)) (extChartAt I (G.parameter z : M) (G.parameter z : M))) = 0 := by
  have hh := HigherCodimensionImmersionGaussTensoriality.normalComponent_comp_ambientDifferentialChart_center
    F (G.parameter z : M)
  rw [HigherCodimensionImmersionSecondFundamentalFormSymmetry.ambientDifferentialChart_center_eq_fderivWithin] at hh
  rw [G.immersionInChart_fderivWithin_eq F z] at hh
  exact hh

/-- Original SOURCE second fundamental form under an arbitrary actual C2
coordinate parameter. The acceleration of the coordinate change is
removed by the DERIVED original normal projection, not by a tensor-field
identity supplied as input. -/
theorem RegularGraphEndPresentation.pointwiseSecondForm_coordinate_parameter
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}})
    {g : A → E} {x : A} (hg : ContDiffAt ℝ 2 g x)
    (hg0 : g x = extChartAt I (G.parameter z : M) (G.parameter z : M)) (v w : A) :
    HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalFormRaw F
      (G.parameter z : M) (fderiv ℝ g x v) (fderiv ℝ g x w) =
    HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M)
      (fderiv ℝ (fun y ↦ fderiv ℝ
        (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M) ∘ g) y v) x w) := by
  have hf : ContDiffAt ℝ 2
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F (G.parameter z : M)) (g x) := by
    rw [hg0]
    exact G.immersionInChart_contDiffAt F z
  have hkill : (HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M)).comp
      (fderiv ℝ (HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart F
        (G.parameter z : M)) (g x)) = 0 := by
    rw [hg0]
    exact G.normalComponent_comp_chart_fderiv_eq_zero F z
  have hc := projected_secondDerivative_comp_at hf hg
    (HigherCodimensionImmersionNormalProjection.normalComponent F (G.parameter z : M)) hkill v w
  rw [hg0] at hc
  rw [G.pointwiseSecondForm_eq_ordinaryHessian F z]
  rw [secondDerivative_slice_eq_at (G.immersionInChart_contDiffAt F z)]
  exact hc.symm

end SteklovLean.Realization.Finite


