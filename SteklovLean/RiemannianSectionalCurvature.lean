module

public import SteklovLean.RiemannianCurvatureMetricSkew

@[expose] public section

/-! Intrinsic sectional quotient and its exact GL2 transformation law. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RiemannianSectionalCurvature
open RiemannianLeviCivita RiemannianLeviRegularity RiemannianCurvature
open Set VectorField RiemannianCurvatureTensorial RiemannianCurvatureMetricSkew
open scoped RealInnerProductSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]

/-- Numerator of the genuine intrinsic Levi--Civita sectional-curvature quotient
in two supplied tangent fields. -/
def metricNumerator
    (X Y : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  inner ℝ (riemann I X Y Y p) (X p)

/-- Gram determinant of the two genuine tangent fields in the intrinsic metric. -/
def gramDet
    (X Y : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  inner ℝ (X p) (X p) * inner ℝ (Y p) (Y p) -
    inner ℝ (X p) (Y p) ^ 2

/-- The actual sectional quotient in a supplied pair of tangent fields.
It is meaningful where `gramDet` is nonzero. -/
def sectionalQuotient
    (X Y : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  metricNumerator I X Y p / gramDet I X Y p

set_option linter.style.haveILetI false in
set_option linter.unusedSectionVars false in
/-- Linear independence of the two actual tangent vectors makes the
intrinsic Gram determinant strictly positive. -/
theorem gramDet_pos_of_linearIndependent

    (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hli : LinearIndependent ℝ ![X p, Y p]) :
    0 < gramDet I X Y p := by
  have hdet : 0 < (Matrix.gram ℝ ![X p, Y p]).det :=
    (Matrix.posDef_gram_of_linearIndependent hli).det_pos
  have heq : gramDet I X Y p = (Matrix.gram ℝ ![X p, Y p]).det := by
    simp [gramDet, Matrix.det_fin_two, Matrix.gram_apply, real_inner_comm, sq]
  rwa [heq]

set_option linter.style.haveILetI false in
/-- For a C2 intrinsic metric and globally C² tangent fields, the genuine
intrinsic curvature numerator is continuous even across the physical
boundary and compact core. -/
theorem metricNumerator_continuous

    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y)) :
    Continuous (metricNumerator I X Y) := by
  have hR := riemann_continuous I X Y Y hX hY hY
  have hXc := hX.continuous
  change Continuous (fun p => inner ℝ (riemann I X Y Y p) (X p))
  exact hR.inner_bundle hXc

set_option linter.style.haveILetI false in
set_option linter.unusedSectionVars false in
/-- The intrinsic Gram determinant of globally C² fields is continuous. -/
theorem gramDet_continuous

    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y)) :
    Continuous (gramDet I X Y) := by
  have hXc := hX.continuous
  have hYc := hY.continuous
  have hXX := hXc.inner_bundle hXc
  have hYY := hYc.inner_bundle hYc
  have hXY := hXc.inner_bundle hYc
  change Continuous (fun p => inner ℝ (X p) (X p) * inner ℝ (Y p) (Y p) -
    inner ℝ (X p) (Y p) ^ 2)
  exact (hXX.mul hYY).sub (hXY.pow 2)

/-- The native sectional quotient is continuous wherever its supplied
frame has nonzero intrinsic Gram determinant. -/
theorem sectionalQuotient_continuousAt

    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) (hden : gramDet I X Y p ≠ 0) :
    ContinuousAt (sectionalQuotient I X Y) p := by
  exact (metricNumerator_continuous I X Y hX hY).continuousAt.div
    (gramDet_continuous I X Y hX hY).continuousAt hden

/-- The geometric frame condition, rather than a separately supplied
denominator premise, suffices for continuity of the native quotient. -/
theorem sectionalQuotient_continuousAt_of_linearIndependent

    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) (hli : LinearIndependent ℝ ![X p, Y p]) :
    ContinuousAt (sectionalQuotient I X Y) p :=
  sectionalQuotient_continuousAt I X Y hX hY p
    (ne_of_gt (gramDet_pos_of_linearIndependent I X Y p hli))


set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- The native Riemann commutator vanishes on equal first directions. -/
theorem riemann_self_eq_zero

    (X Z : ∀ p : M, TangentSpace I p) (p : M) :
    riemann I X X Z p = 0 := by
  have hswap := riemann_swap I X X Z p
  have htwo : riemann I X X Z p +
      riemann I X X Z p = 0 := by
    calc
      _ = riemann I X X Z p +
          -riemann I X X Z p :=
        congrArg (fun v => riemann I X X Z p + v) hswap
      _ = 0 := add_neg_cancel _
  have hsmul : (2 : ℝ) • riemann I X X Z p = 0 := by
    simpa [two_smul] using htwo
  exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)

/-- If two supplied tangent fields are transformed by a C2 2x2 matrix
of scalar functions, the original curvature operator in its first two
slots transforms by the pointwise determinant. No dimensionality
assumption on the ambient tangent model is needed for this span law. -/
theorem riemann_linearCombination_first_two

    (a b c d : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) 2 a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) 2 b)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) 2 c)
    (hd : ContMDiff I 𝓘(ℝ, ℝ) 2 d)
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    riemann I (a • X + b • Y) (c • X + d • Y) Z p =
      (a p * d p - b p * c p) • riemann I X Y Z p := by
  have hAX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (a • X)) := ha.smul_section hX
  have hBY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (b • Y)) := hb.smul_section hY
  have hCX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X)) := hc.smul_section hX
  have hDY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (d • Y)) := hd.smul_section hY
  have hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X + d • Y)) :=
    hCX.add_section hDY
  rw [riemann_add_first I (a • X) (b • Y)
      (c • X + d • Y) Z hAX hBY hV hZ p,
    riemann_add_second I (a • X) (c • X) (d • Y) Z
      hAX hCX hDY hZ p,
    riemann_add_second I (b • Y) (c • X) (d • Y) Z
      hBY hCX hDY hZ p]
  rw [riemann_smul_first I a ha X (c • X) Z hX hCX hZ p,
    riemann_smul_first I a ha X (d • Y) Z hX hDY hZ p,
    riemann_smul_first I b hb Y (c • X) Z hY hCX hZ p,
    riemann_smul_first I b hb Y (d • Y) Z hY hDY hZ p]
  rw [riemann_smul_second I c hc X X Z hX hX hZ p,
    riemann_smul_second I d hd X Y Z hX hY hZ p,
    riemann_smul_second I c hc Y X Z hY hX hZ p,
    riemann_smul_second I d hd Y Y Z hY hY hZ p]
  rw [riemann_self_eq_zero I X Z p,
    riemann_self_eq_zero I Y Z p,
    riemann_swap I Y X Z p]
  module

/-- The actual native curvature numerator transforms by the square
of the determinant of a smooth 2x2 change of supplied fields. -/
theorem metricNumerator_linearCombination

    (a b c d : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) 2 a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) 2 b)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) 2 c)
    (hd : ContMDiff I 𝓘(ℝ, ℝ) 2 d)
    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) :
    metricNumerator I (a • X + b • Y) (c • X + d • Y) p =
      (a p * d p - b p * c p)^2 * metricNumerator I X Y p := by
  have hCX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X)) := hc.smul_section hX
  have hDY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (d • Y)) := hd.smul_section hY
  have hXX : inner ℝ (riemann I X Y X p) (X p) = 0 := by
    have hsk := riemann_metric_skew I X Y X X hX hY hX hX p
    change inner ℝ (riemann I X Y X p) (X p) +
      inner ℝ (X p) (riemann I X Y X p) = 0 at hsk
    rw [real_inner_comm (riemann I X Y X p) (X p)] at hsk
    linarith
  have hYY : inner ℝ (riemann I X Y Y p) (Y p) = 0 := by
    have hsk := riemann_metric_skew I X Y Y Y hX hY hY hY p
    change inner ℝ (riemann I X Y Y p) (Y p) +
      inner ℝ (Y p) (riemann I X Y Y p) = 0 at hsk
    rw [real_inner_comm (riemann I X Y Y p) (Y p)] at hsk
    linarith
  have hXY : inner ℝ (riemann I X Y X p) (Y p) =
      -inner ℝ (riemann I X Y Y p) (X p) := by
    have hsk := riemann_metric_skew I X Y X Y hX hY hX hY p
    change inner ℝ (riemann I X Y X p) (Y p) +
      inner ℝ (X p) (riemann I X Y Y p) = 0 at hsk
    rw [real_inner_comm (riemann I X Y Y p) (X p)] at hsk
    linarith
  change inner ℝ
      (riemann I (a • X + b • Y) (c • X + d • Y)
        (c • X + d • Y) p)
      (a p • X p + b p • Y p) =
    (a p * d p - b p * c p)^2 *
      inner ℝ (riemann I X Y Y p) (X p)
  rw [riemann_linearCombination_first_two I a b c d
    ha hb hc hd X Y (c • X + d • Y) hX hY
    (hCX.add_section hDY) p]
  rw [riemann_add_third I X Y (c • X) (d • Y)
      hX hY hCX hDY p,
    riemann_smul_third I c hc X Y X hX hY hX p,
    riemann_smul_third I d hd X Y Y hX hY hY p]
  simp only [real_inner_smul_left, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [hXX, hYY, hXY]
  ring

/-- The intrinsic Gram determinant transforms by the same determinant
square under an arbitrary 2x2 scalar change of supplied fields. -/
theorem gramDet_linearCombination

    (a b c d : M → ℝ)
    (X Y : ∀ p : M, TangentSpace I p) (p : M) :
    gramDet I (a • X + b • Y) (c • X + d • Y) p =
      (a p * d p - b p * c p)^2 * gramDet I X Y p := by
  change inner ℝ (a p • X p + b p • Y p) (a p • X p + b p • Y p) *
      inner ℝ (c p • X p + d p • Y p) (c p • X p + d p • Y p) -
      inner ℝ (a p • X p + b p • Y p) (c p • X p + d p • Y p)^2 =
    (a p * d p - b p * c p)^2 *
      (inner ℝ (X p) (X p) * inner ℝ (Y p) (Y p) -
        inner ℝ (X p) (Y p)^2)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (X p) (Y p)]
  ring

/-- The actual native sectional quotient is invariant under every
smooth 2x2 change of supplied fields whose determinant is nonzero at
the point. This is the full GL2 coefficient law, before local-frame
transition coefficients are constructed from a surface chart. -/
theorem sectionalQuotient_linearCombination

    (a b c d : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) 2 a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) 2 b)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) 2 c)
    (hd : ContMDiff I 𝓘(ℝ, ℝ) 2 d)
    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) (hdet : a p * d p - b p * c p ≠ 0) :
    sectionalQuotient I (a • X + b • Y) (c • X + d • Y) p =
      sectionalQuotient I X Y p := by
  rw [sectionalQuotient, sectionalQuotient,
    metricNumerator_linearCombination I a b c d ha hb hc hd X Y hX hY p,
    gramDet_linearCombination I a b c d X Y p]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hdet)

end SteklovLean.RiemannianSectionalCurvature


