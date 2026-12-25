module

public import SteklovLean.ImmersionGlobalGaussNumerator
public import SteklovLean.ImmersionGlobalMinimalGaussSign
public import SteklovLean.ImmersionGlobalTangentValue

@[expose] public section

/-! Equality of genuine intrinsic and extrinsic Gaussian curvature on the
whole original immersed surface, including compact core and boundary.
The proof uses global C2 extensions of the actual pointwise orthonormal frame
and the already proved full-source Gauss tensor equation. -/

noncomputable section
set_option linter.style.haveILetI false
open Bundle Manifold Module
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.ImmersionGlobalGaussScalarEquality
open ImmersionCoordinates ImmersionGaussFormula
open ImmersionNativeGaussianScalar ImmersionGlobalNativeSectionalQuotient
open ImmersionGlobalMinimalGaussSign ImmersionPointwiseSecondFundamentalForm
open ImmersionMinimalCoordinates ImmersionPullbackMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The invariant induced-Levi Gaussian scalar equals the canonical second-fundamental-form Gauss scalar at every original source point. No minimality hypothesis is needed. -/
theorem nativeGaussianScalar_eq_canonicalExtrinsic
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (hE : Module.finrank ℝ E = 2)
    (e : Basis (Fin 2) ℝ E) (p : M) :
    nativeGaussianScalar F e p = canonicalExtrinsicGaussScalar F hE p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  obtain ⟨U, hU, hUval⟩ :=
    ImmersionGlobalTangentValue.exists_global_C2_tangent_with_value p e hE (b 0)
  obtain ⟨V, hV, hVval⟩ :=
    ImmersionGlobalTangentValue.exists_global_C2_tangent_with_value p e hE (b 1)
  have hli : LinearIndependent ℝ ![U p, V p] := by
    rw [hUval, hVval]
    have hfun : ![b 0, b 1] = (fun i : Fin 2 => b i) := by
      funext i
      fin_cases i <;> rfl
    rw [hfun]
    exact b.orthonormal.linearIndependent
  have hquot := nativeGaussianScalar_eq_quotient F hF e p U V hU hV hli
  have hnum := ImmersionGlobalGaussNumerator.nativeMetricNumerator_eq_secondFundamental
    F hF U V hU hV p
  have hgram : nativeGramDet F U V p = 1 := by
    have h01 : inner ℝ (b 0) (b 1) = 0 := by
      exact b.orthonormal.inner_eq_zero (by decide)
    simp [nativeGramDet, hUval, hVval, h01]
  have hBu (X : TangentSpace I p) :
      secondFundamentalForm F U p X =
        (pointwiseSecondFundamentalForm F p (b 0) X : Ambient3) := by
    rw [secondFundamentalForm_apply_eq_pointwise_coe F p U
      ((hU p).mdifferentiableAt (by norm_num))
      (((ImmersionSecondFundamentalRegularity.ambientPushforward_contMDiff_two
        F hF U hU) p).mdifferentiableAt (by norm_num)) X, hUval]
  have hBv (X : TangentSpace I p) :
      secondFundamentalForm F V p X =
        (pointwiseSecondFundamentalForm F p (b 1) X : Ambient3) := by
    rw [secondFundamentalForm_apply_eq_pointwise_coe F p V
      ((hV p).mdifferentiableAt (by norm_num))
      (((ImmersionSecondFundamentalRegularity.ambientPushforward_contMDiff_two
        F hF V hV) p).mdifferentiableAt (by norm_num)) X, hVval]
  rw [hquot, nativeSectionalQuotient, hnum, hgram, div_one]
  rw [hBu (U p), hBv (V p), hBv (U p), hBu (V p), hUval, hVval]
  simp only [canonicalExtrinsicGaussScalar, ambientPointwiseSecondFundamentalForm_apply]
  simp only [b, real_inner_comm]


end SteklovLean.ImmersionGlobalGaussScalarEquality


