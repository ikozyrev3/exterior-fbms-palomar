module

public import SteklovLean.ImmersionGlobalNativeCurvatureAdditivity
public import SteklovLean.ImmersionGlobalNativeCurvatureMetricSkew
public import SteklovLean.ImmersionGlobalNativeCurvatureThirdTensorial
public import SteklovLean.ImmersionGlobalNativeSectionalQuotient

@[expose] public section

/-!
# Pointwise determinant law for the actual induced-Levi curvature

The tensoriality and antisymmetry of the original curvature commutator
imply the determinant transformation law in its first two slots.
-/

noncomputable section
open Bundle Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ImmersionGlobalNativeCurvatureGL2

open ImmersionCoordinates ImmersionGlobalNativeCurvatureRegularity
open ImmersionGlobalNativeCurvatureTensorialDirections
open ImmersionGlobalNativeCurvatureAdditivity
open ImmersionGlobalNativeCurvatureThirdTensorial
open ImmersionGlobalNativeCurvatureMetricSkew
open ImmersionGlobalNativeSectionalQuotient
open ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- The native Riemann commutator vanishes on equal first directions. -/
theorem globalNativeRiemann_self_eq_zero
    (F : C2Immersion (M := M) I)
    (X Z : ∀ p : M, TangentSpace I p) (p : M) :
    globalNativeRiemann F X X Z p = 0 := by
  have hswap := globalNativeRiemann_swap F X X Z p
  have htwo : globalNativeRiemann F X X Z p +
      globalNativeRiemann F X X Z p = 0 := by
    calc
      _ = globalNativeRiemann F X X Z p +
          -globalNativeRiemann F X X Z p :=
        congrArg (fun v => globalNativeRiemann F X X Z p + v) hswap
      _ = 0 := add_neg_cancel _
  have hsmul : (2 : ℝ) • globalNativeRiemann F X X Z p = 0 := by
    simpa [two_smul] using htwo
  exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)

/-- If two supplied tangent fields are transformed by a C2 2x2 matrix
of scalar functions, the original curvature operator in its first two
slots transforms by the pointwise determinant. No dimensionality
assumption on the ambient tangent model is needed for this span law. -/
theorem globalNativeRiemann_linearCombination_first_two
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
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
    globalNativeRiemann F (a • X + b • Y) (c • X + d • Y) Z p =
      (a p * d p - b p * c p) • globalNativeRiemann F X Y Z p := by
  have hAX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (a • X)) := ha.smul_section hX
  have hBY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (b • Y)) := hb.smul_section hY
  have hCX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X)) := hc.smul_section hX
  have hDY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (d • Y)) := hd.smul_section hY
  have hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X + d • Y)) :=
    hCX.add_section hDY
  rw [globalNativeRiemann_add_first F hF (a • X) (b • Y)
      (c • X + d • Y) Z hAX hBY hV hZ p,
    globalNativeRiemann_add_second F hF (a • X) (c • X) (d • Y) Z
      hAX hCX hDY hZ p,
    globalNativeRiemann_add_second F hF (b • Y) (c • X) (d • Y) Z
      hBY hCX hDY hZ p]
  rw [globalNativeRiemann_smul_first F hF a ha X (c • X) Z hX hCX hZ p,
    globalNativeRiemann_smul_first F hF a ha X (d • Y) Z hX hDY hZ p,
    globalNativeRiemann_smul_first F hF b hb Y (c • X) Z hY hCX hZ p,
    globalNativeRiemann_smul_first F hF b hb Y (d • Y) Z hY hDY hZ p]
  rw [globalNativeRiemann_smul_second F hF c hc X X Z hX hX hZ p,
    globalNativeRiemann_smul_second F hF d hd X Y Z hX hY hZ p,
    globalNativeRiemann_smul_second F hF c hc Y X Z hY hX hZ p,
    globalNativeRiemann_smul_second F hF d hd Y Y Z hY hY hZ p]
  rw [globalNativeRiemann_self_eq_zero F X Z p,
    globalNativeRiemann_self_eq_zero F Y Z p,
    globalNativeRiemann_swap F Y X Z p]
  module

/-- The actual native curvature numerator transforms by the square
of the determinant of a smooth 2x2 change of supplied fields. -/
theorem nativeMetricNumerator_linearCombination
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (a b c d : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) 2 a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) 2 b)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) 2 c)
    (hd : ContMDiff I 𝓘(ℝ, ℝ) 2 d)
    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) :
    nativeMetricNumerator F (a • X + b • Y) (c • X + d • Y) p =
      (a p * d p - b p * c p)^2 * nativeMetricNumerator F X Y p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  have hCX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X)) := hc.smul_section hX
  have hDY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (d • Y)) := hd.smul_section hY
  have hXX : inner ℝ (globalNativeRiemann F X Y X p) (X p) = 0 := by
    have hsk := globalNativeRiemann_metric_skew F hF X Y X X hX hY hX hX p
    change inner ℝ (globalNativeRiemann F X Y X p) (X p) +
      inner ℝ (X p) (globalNativeRiemann F X Y X p) = 0 at hsk
    rw [real_inner_comm (globalNativeRiemann F X Y X p) (X p)] at hsk
    linarith
  have hYY : inner ℝ (globalNativeRiemann F X Y Y p) (Y p) = 0 := by
    have hsk := globalNativeRiemann_metric_skew F hF X Y Y Y hX hY hY hY p
    change inner ℝ (globalNativeRiemann F X Y Y p) (Y p) +
      inner ℝ (Y p) (globalNativeRiemann F X Y Y p) = 0 at hsk
    rw [real_inner_comm (globalNativeRiemann F X Y Y p) (Y p)] at hsk
    linarith
  have hXY : inner ℝ (globalNativeRiemann F X Y X p) (Y p) =
      -inner ℝ (globalNativeRiemann F X Y Y p) (X p) := by
    have hsk := globalNativeRiemann_metric_skew F hF X Y X Y hX hY hX hY p
    change inner ℝ (globalNativeRiemann F X Y X p) (Y p) +
      inner ℝ (X p) (globalNativeRiemann F X Y Y p) = 0 at hsk
    rw [real_inner_comm (globalNativeRiemann F X Y Y p) (X p)] at hsk
    linarith
  change inner ℝ
      (globalNativeRiemann F (a • X + b • Y) (c • X + d • Y)
        (c • X + d • Y) p)
      (a p • X p + b p • Y p) =
    (a p * d p - b p * c p)^2 *
      inner ℝ (globalNativeRiemann F X Y Y p) (X p)
  rw [globalNativeRiemann_linearCombination_first_two F hF a b c d
    ha hb hc hd X Y (c • X + d • Y) hX hY
    (hCX.add_section hDY) p]
  rw [globalNativeRiemann_add_third F hF X Y (c • X) (d • Y)
      hX hY hCX hDY p,
    globalNativeRiemann_smul_third F hF c hc X Y X hX hY hX p,
    globalNativeRiemann_smul_third F hF d hd X Y Y hX hY hY p]
  simp only [real_inner_smul_left, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [hXX, hYY, hXY]
  ring

/-- The induced Gram determinant transforms by the same determinant
square under an arbitrary 2x2 scalar change of supplied fields. -/
theorem nativeGramDet_linearCombination
    (F : C2Immersion (M := M) I)
    (a b c d : M → ℝ)
    (X Y : ∀ p : M, TangentSpace I p) (p : M) :
    nativeGramDet F (a • X + b • Y) (c • X + d • Y) p =
      (a p * d p - b p * c p)^2 * nativeGramDet F X Y p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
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
theorem nativeSectionalQuotient_linearCombination
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (a b c d : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) 2 a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) 2 b)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) 2 c)
    (hd : ContMDiff I 𝓘(ℝ, ℝ) 2 d)
    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) (hdet : a p * d p - b p * c p ≠ 0) :
    nativeSectionalQuotient F (a • X + b • Y) (c • X + d • Y) p =
      nativeSectionalQuotient F X Y p := by
  rw [nativeSectionalQuotient, nativeSectionalQuotient,
    nativeMetricNumerator_linearCombination F hF a b c d ha hb hc hd X Y hX hY p,
    nativeGramDet_linearCombination F a b c d X Y p]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hdet)

end SteklovLean.ImmersionGlobalNativeCurvatureGL2


