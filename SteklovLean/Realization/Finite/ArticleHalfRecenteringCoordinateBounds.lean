module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import SteklovLean.Realization.Finite.ArticleBridgeRecenteringChart

@[expose] public section

/-! Quantitative consequences of the exact marked-origin displacement for the
actual half-centre recentering map. -/

noncomputable section
open Filter
open scoped RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite

/-- At zero height and zero tangent slope the displayed frame transpose is
the identity on the actual ambient Euclidean space. -/
theorem articleHalfRecenteringQTranspose_zero_parameters
    (X : ExteriorAmbient) :
    articleHalfRecenteringQTranspose 0 0 X = X := by
  ext i
  fin_cases i <;>
    simp [articleHalfRecenteringQTranspose, articleHalfRecenteringQColumn0,
      articleHalfRecenteringQColumn1, articleHalfRecenteringQColumn2,
      articleHalfRecenteringQMeridian, articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine, sphereChartXAxis,
      EuclideanSpace.single, PiLp.inner_apply]

/-- With zero marked height and zero boundary slope, the actual charted frame
is the identity frame. Consequently the article's recentering map is exactly
the identity on the unit chart ball. This is the base member of the parameter
family needed for quantitative perturbation estimates. -/
theorem articleHalfRecenteringMap_zero_parameters_eq_self
    (X : ExteriorAmbient) (hX : ‖X‖ < 1) :
    articleHalfRecenteringMap 0 0 X = X := by
  rw [articleHalfRecenteringMap,
    articleHalfRecenteringQTranspose_zero_parameters]
  exact sphereChartInverse_leftInverse X hX


/-- Before applying the inverse chart, the actual transposed frame applied to
the source chart is jointly smooth in the parameters and source point. This
intermediate map is global in the parameters and is the compactness input for
keeping the inverse-chart pole uniformly away from a compact source patch. -/
theorem articleHalfRecenteringQTranspose_chart_joint_contDiffAt
    (m p : ℝ) (X : ExteriorAmbient)
    (hden : sphereChartDenom X ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        articleHalfRecenteringQTranspose z.1.1 z.1.2 (sphereChart z.2))
      ((m,p),X) := by
  let z0 : (ℝ × ℝ) × ExteriorAmbient := ((m,p),X)
  have hcol0Param : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => articleHalfRecenteringQColumn0 q.1) (m,p) := by
    fun_prop (disch := positivity) [articleHalfRecenteringQColumn0,
      articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine]
  have hcol1Param : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => articleHalfRecenteringQColumn1 q.1 q.2) (m,p) := by
    fun_prop (disch := positivity) [articleHalfRecenteringQColumn1,
      articleHalfRecenteringQMeridian,
      articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine]
  have hcol2Param : ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => articleHalfRecenteringQColumn2 q.1 q.2) (m,p) := by
    fun_prop (disch := positivity) [articleHalfRecenteringQColumn2,
      articleHalfRecenteringQMeridian,
      articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine]
  have hcol0 : ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        articleHalfRecenteringQColumn0 z.1.1) z0 := by
    simpa only [z0, Function.comp_def] using
      hcol0Param.comp z0 contDiffAt_fst
  have hcol1 : ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        articleHalfRecenteringQColumn1 z.1.1 z.1.2) z0 := by
    simpa only [z0, Function.comp_def] using
      hcol1Param.comp z0 contDiffAt_fst
  have hcol2 : ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        articleHalfRecenteringQColumn2 z.1.1 z.1.2) z0 := by
    simpa only [z0, Function.comp_def] using
      hcol2Param.comp z0 contDiffAt_fst
  have hchart : ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient => sphereChart z.2) z0 := by
    simpa only [z0, Function.comp_def] using
      (sphereChart_contDiffAt_of_denom_ne X hden).comp z0 contDiffAt_snd
  have hinner0 : ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        inner ℝ (sphereChart z.2)
          (articleHalfRecenteringQColumn0 z.1.1)) z0 :=
    hchart.inner ℝ hcol0
  have hinner1 : ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        inner ℝ (sphereChart z.2)
          (articleHalfRecenteringQColumn1 z.1.1 z.1.2)) z0 :=
    hchart.inner ℝ hcol1
  have hinner2 : ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        inner ℝ (sphereChart z.2)
          (articleHalfRecenteringQColumn2 z.1.1 z.1.2)) z0 :=
    hchart.inner ℝ hcol2
  have haxis0 : ContDiffAt ℝ ⊤
      (fun _ : (ℝ × ℝ) × ExteriorAmbient => sphereChartXAxis) z0 :=
    contDiffAt_const
  have haxis1 : ContDiffAt ℝ ⊤
      (fun _ : (ℝ × ℝ) × ExteriorAmbient =>
        (EuclideanSpace.single 1 (1 : ℝ) : ExteriorAmbient)) z0 :=
    contDiffAt_const
  have haxis2 : ContDiffAt ℝ ⊤
      (fun _ : (ℝ × ℝ) × ExteriorAmbient =>
        (EuclideanSpace.single 2 (1 : ℝ) : ExteriorAmbient)) z0 :=
    contDiffAt_const
  change ContDiffAt ℝ ⊤ (fun z : (ℝ × ℝ) × ExteriorAmbient =>
    (inner ℝ (sphereChart z.2)
        (articleHalfRecenteringQColumn0 z.1.1)) • sphereChartXAxis +
      (inner ℝ (sphereChart z.2)
        (articleHalfRecenteringQColumn1 z.1.1 z.1.2)) •
        EuclideanSpace.single 1 1 +
      (inner ℝ (sphereChart z.2)
        (articleHalfRecenteringQColumn2 z.1.1 z.1.2)) •
        EuclideanSpace.single 2 1) z0
  exact ((hinner0.smul haxis0).add (hinner1.smul haxis1)).add
    (hinner2.smul haxis2)

theorem exists_uniform_recentering_parameter_radius
    {P V : Type*} [PseudoMetricSpace P] [PseudoMetricSpace V]
    (K : Set P) (hK : IsCompact K) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (f : (P × ℝ) × ℝ → V) (base : P → V)
    (hf : ContinuousOn f ((K ×ˢ Metric.closedBall (0 : ℝ) R) ×ˢ
      Metric.closedBall (0 : ℝ) R))
    (hzero : ∀ p ∈ K, f ((p, 0), 0) = base p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∀ p ∈ K, ∀ t a,
      |t| < δ → |a| < δ → dist (f ((p, t), a)) (base p) < ε := by
  let D : Set ((P × ℝ) × ℝ) :=
    (K ×ˢ Metric.closedBall (0 : ℝ) R) ×ˢ Metric.closedBall (0 : ℝ) R
  have hD : IsCompact D :=
    (hK.prod (isCompact_closedBall (0 : ℝ) R)).prod
      (isCompact_closedBall (0 : ℝ) R)
  have hfUniform : UniformContinuousOn f D := hD.uniformContinuousOn_of_continuous hf
  have hfRestrict : UniformContinuous (fun z : D => f z.1) := by
    rw [uniformContinuousOn_iff_restrict] at hfUniform
    exact hfUniform
  obtain ⟨δ₀, hδ₀, hcontrol⟩ := Metric.uniformContinuous_iff.mp hfRestrict ε hε
  refine ⟨min R δ₀, lt_min hR hδ₀, min_le_left _ _, ?_⟩
  intro p hp t a ht ha
  have htRadius : |t| < δ₀ := lt_of_lt_of_le ht (min_le_right _ _)
  have haRadius : |a| < δ₀ := lt_of_lt_of_le ha (min_le_right _ _)
  have htClosed : t ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (le_of_lt ht).trans (min_le_left _ _)
  have haClosed : a ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (le_of_lt ha).trans (min_le_left _ _)
  have hzeroClosed : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, dist_self]
    exact hR.le
  let z : D := ⟨((p,t),a), ⟨⟨hp,htClosed⟩,haClosed⟩⟩
  let z₀ : D := ⟨((p,0),0), ⟨⟨hp,hzeroClosed⟩,hzeroClosed⟩⟩
  have hdist : dist z z₀ = max |t| |a| := by
    change max (dist (p,t) (p,0)) (dist a (0 : ℝ)) = max |t| |a|
    simp [dist_prod_same_left]
  have hdistRadius : dist z z₀ < δ₀ := by
    rw [hdist]
    exact max_lt_iff.mpr ⟨htRadius,haRadius⟩
  have hclose := hcontrol hdistRadius
  have hclose' : dist (f ((p,t),a)) (f ((p,0),0)) < ε := by
    simpa [D,z,z₀] using hclose
  rw [hzero p hp] at hclose'
  exact hclose'

/-- On every closed source ball strictly inside the chart ball, one common
small parameter radius keeps the article's rotated chart values away from
the inverse-chart pole. This compact-uniform statement supplies a genuine
common domain for the smooth recentering family on an entire source patch. -/
theorem articleHalfRecenteringMap_exists_uniform_pole_free_radius
    (r : ℝ) (hr1 : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : ExteriorAmbient, ‖X‖ ≤ r →
      ∀ m p, |m| < δ → |p| < δ →
        articleHalfRecenteringQTranspose m p (sphereChart X) +
          sphereChartXAxis ≠ 0 := by
  let sourceBall : Set ExteriorAmbient := Metric.closedBall 0 r
  let parameterBall : Set ℝ := Metric.closedBall 0 1
  let domain : Set ((ExteriorAmbient × ℝ) × ℝ) :=
    (sourceBall ×ˢ parameterBall) ×ˢ parameterBall
  let middle : ((ExteriorAmbient × ℝ) × ℝ) → ExteriorAmbient := fun z =>
    articleHalfRecenteringQTranspose z.1.2 z.2 (sphereChart z.1.1) +
      sphereChartXAxis
  let base : ExteriorAmbient → ExteriorAmbient := fun X =>
    sphereChart X + sphereChartXAxis
  have hsourceBall : IsCompact sourceBall := isCompact_closedBall 0 r
  have hparameterBall : IsCompact parameterBall := isCompact_closedBall 0 1
  have hdomain : IsCompact domain := by
    exact (hsourceBall.prod hparameterBall).prod hparameterBall
  have hmiddleContinuous : ContinuousOn middle domain := by
    intro z hz
    rcases hz with ⟨⟨hX, hm⟩, hp⟩
    have hXnorm : ‖z.1.1‖ ≤ r := by
      simpa [sourceBall, Metric.mem_closedBall, dist_eq_norm] using hX
    have hXlt : ‖z.1.1‖ < 1 := lt_of_le_of_lt hXnorm hr1
    have hden : sphereChartDenom z.1.1 ≠ 0 :=
      ne_of_gt (sphereChartDenom_pos_of_norm_lt_one z.1.1 hXlt)
    have hframe := articleHalfRecenteringQTranspose_chart_joint_contDiffAt
      z.1.2 z.2 z.1.1 hden
    have hreorder : ContDiffAt ℝ ⊤
        (fun w : (ExteriorAmbient × ℝ) × ℝ => ((w.1.2,w.2),w.1.1)) z := by
      fun_prop
    have hframeAt := hframe.comp z hreorder
    have hframeAt' : ContDiffAt ℝ ⊤
        (fun w : (ExteriorAmbient × ℝ) × ℝ =>
          articleHalfRecenteringQTranspose w.1.2 w.2 (sphereChart w.1.1)) z := by
      simpa only [Function.comp_def] using hframeAt
    change ContinuousWithinAt
      (fun w : (ExteriorAmbient × ℝ) × ℝ =>
        articleHalfRecenteringQTranspose w.1.2 w.2 (sphereChart w.1.1) +
          sphereChartXAxis) domain z
    exact hframeAt'.continuousAt.add continuousAt_const |>.continuousWithinAt
  have hzero : ∀ X ∈ sourceBall, middle ((X,0),0) = base X := by
    intro X hX
    simp only [middle, base]
    rw [articleHalfRecenteringQTranspose_zero_parameters]
  have hbound := exists_uniform_recentering_parameter_radius
    sourceBall hsourceBall (1 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    middle base hmiddleContinuous hzero
  obtain ⟨δ₀, hδ₀, hδ₀one, hclose⟩ := hbound
  refine ⟨min 1 δ₀, lt_min (by norm_num) hδ₀, ?_⟩
  intro X hXnorm m p hm hp
  have hXmem : X ∈ sourceBall := by
    simpa [sourceBall, Metric.mem_closedBall, dist_eq_norm] using hXnorm
  have hm₁ : |m| < δ₀ := lt_of_lt_of_le hm (min_le_right _ _)
  have hp₁ : |p| < δ₀ := lt_of_lt_of_le hp (min_le_right _ _)
  have hcloseBase : dist (middle ((X,m),p)) (base X) < 1 / 2 := by
    exact hclose X hXmem m p hm₁ hp₁
  have hXlt : ‖X‖ < 1 := lt_of_le_of_lt hXnorm hr1
  have hcoord : |X.ofLp 0| ≤ ‖X‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le X (0 : Fin 3)
  have hxlower : -‖X‖ ≤ X.ofLp 0 := (abs_le.mp hcoord).1
  have hnormsq : ‖X‖ ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg X) (by norm_num)).2 hXlt
  have hdenpos : 0 < sphereChartDenom X :=
    sphereChartDenom_pos_of_norm_lt_one X hXlt
  have hdenupper : sphereChartDenom X < 9 / 4 := by
    unfold sphereChartDenom
    nlinarith
  have hratio : 1 < 4 / sphereChartDenom X := by
    rw [lt_div_iff₀ hdenpos]
    linarith
  have hgap : 1 < ‖base X‖ := by
    have hformula := sphereChart_addXAxis_norm_sq_eq_four_div X hXlt
    have hsquared : (1 : ℝ) ^ 2 < ‖base X‖ ^ 2 := by
      rw [hformula]
      norm_num
      exact hratio
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg (base X))).mp hsquared
  have hnotPole : middle ((X,m),p) ≠ 0 := by
    intro hzeroMiddle
    have hdistEq : dist (middle ((X,m),p)) (base X) = ‖base X‖ := by
      rw [dist_eq_norm, hzeroMiddle]
      simp only [zero_sub, base, norm_neg, add_comm]
    rw [hdistEq] at hcloseBase
    linarith
  simpa [middle] using hnotPole

/-- The actual half-centre recentering map is jointly smooth in the two
article parameters and the source chart point wherever the source chart and
the rotated inverse chart are regular. This records the full open-domain
regularity of the chart conjugation, rather than only its parameter slice at
the identity member. -/
theorem articleHalfRecenteringMap_joint_contDiffAt_of_regular
    (m p : ℝ) (X : ExteriorAmbient)
    (hden : sphereChartDenom X ≠ 0)
    (hnotSouth :
      articleHalfRecenteringQTranspose m p (sphereChart X) +
        sphereChartXAxis ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun z : (ℝ × ℝ) × ExteriorAmbient =>
        articleHalfRecenteringMap z.1.1 z.1.2 z.2)
      ((m,p),X) := by
  let z0 : (ℝ × ℝ) × ExteriorAmbient := ((m,p),X)
  let middle : (ℝ × ℝ) × ExteriorAmbient → ExteriorAmbient := fun z =>
    articleHalfRecenteringQTranspose z.1.1 z.1.2 (sphereChart z.2)
  have hmiddle : ContDiffAt ℝ ⊤ middle z0 := by
    simpa [middle,z0] using
      articleHalfRecenteringQTranspose_chart_joint_contDiffAt m p X hden
  have hinv := sphereChartInverse_contDiffAt_of_not_southPole
    (articleHalfRecenteringQTranspose m p (sphereChart X)) hnotSouth
  have hmiddleValue : middle z0 =
      articleHalfRecenteringQTranspose m p (sphereChart X) := rfl
  change ContDiffAt ℝ ⊤ (sphereChartInverse ∘ middle) z0
  exact hinv.comp_contDiffWithinAt_of_eq z0 hmiddle hmiddleValue

/-- Combining compact pole separation with joint chart regularity gives one
parameter radius on which the actual half-centre map is smooth at every point
of an entire closed source ball strictly inside the sphere-chart domain. -/
theorem articleHalfRecenteringMap_exists_uniform_regular_radius
    (r : ℝ) (hr1 : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : ExteriorAmbient, ‖X‖ ≤ r →
      ∀ m p, |m| < δ → |p| < δ →
        articleHalfRecenteringQTranspose m p (sphereChart X) +
          sphereChartXAxis ≠ 0 ∧
        ContDiffAt ℝ ⊤
          (fun z : (ℝ × ℝ) × ExteriorAmbient =>
            articleHalfRecenteringMap z.1.1 z.1.2 z.2)
          ((m,p),X) := by
  obtain ⟨δ,hδ,hpole⟩ :=
    articleHalfRecenteringMap_exists_uniform_pole_free_radius r hr1
  refine ⟨δ,hδ,?_⟩
  intro X hXnorm m p hm hp
  have hXlt : ‖X‖ < 1 := lt_of_le_of_lt hXnorm hr1
  have hden : sphereChartDenom X ≠ 0 :=
    ne_of_gt (sphereChartDenom_pos_of_norm_lt_one X hXlt)
  have hnotSouth := hpole X hXnorm m p hm hp
  exact ⟨hnotSouth,
    articleHalfRecenteringMap_joint_contDiffAt_of_regular m p X hden hnotSouth⟩


/-- The tangential coordinate shift of the old chart origin under the actual
half-centre recentering is quadratic when both the marked height and tangent
slope are bounded by the source small-data parameter. This isolates the
`ε²` marked-origin contribution in the first coordinate-change estimate of
the article's recentering lemma. -/
theorem articleHalfRecenteringMap_zero_tangential_shift_abs_le_sq
    (m p ε : ℝ) (hε : 0 ≤ ε) (hm : |m| ≤ ε) (hp : |p| ≤ ε) :
    |(articleHalfRecenteringMap m p (0 : ExteriorAmbient)).ofLp 1| ≤ ε ^ 2 := by
  have hcomponent :
      (articleHalfRecenteringMap m p (0 : ExteriorAmbient)).ofLp 1 =
        -(m * p / Real.sqrt (1 + p ^ 2)) := by
    rw [articleHalfRecenteringMap_zero]
    simp [EuclideanSpace.single]
  have hroot : 1 ≤ Real.sqrt (1 + p ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg p]
  have hrootpos : 0 < Real.sqrt (1 + p ^ 2) := by linarith
  have hquot : |m * p| / Real.sqrt (1 + p ^ 2) ≤ |m * p| := by
    apply (div_le_iff₀ hrootpos).2
    calc
      |m * p| = |m * p| * 1 := by ring
      _ ≤ |m * p| * Real.sqrt (1 + p ^ 2) :=
        mul_le_mul_of_nonneg_left hroot (abs_nonneg (m * p))
  calc
    |(articleHalfRecenteringMap m p (0 : ExteriorAmbient)).ofLp 1| =
        |m * p| / Real.sqrt (1 + p ^ 2) := by
          rw [hcomponent, abs_neg, abs_div, abs_of_pos hrootpos]
    _ ≤ |m * p| := hquot
    _ = |m| * |p| := abs_mul _ _
    _ ≤ ε * ε := mul_le_mul hm hp (abs_nonneg p) hε
    _ = ε ^ 2 := by ring


end SteklovLean.Realization.Finite


