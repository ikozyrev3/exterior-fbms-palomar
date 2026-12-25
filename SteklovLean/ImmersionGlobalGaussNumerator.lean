module

public import SteklovLean.ImmersionGlobalGaussTensor
public import SteklovLean.ImmersionGlobalNativeSectionalQuotient

@[expose] public section

/-! The intrinsic sectional-curvature numerator is the genuine extrinsic
Gauss contraction in arbitrary globally C2 tangent fields on the full source. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.ImmersionGlobalGaussNumerator
open ImmersionCoordinates ImmersionGaussFormula
open ImmersionGlobalNativeSectionalQuotient
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact induced-Levi sectional numerator from the actual second fundamental form, including compact-core and boundary points. -/
theorem nativeMetricNumerator_eq_secondFundamental
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (X Y : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (p : M) :
    nativeMetricNumerator F X Y p =
      inner ℝ (secondFundamentalForm F Y p (Y p))
        (secondFundamentalForm F X p (X p)) -
      inner ℝ (secondFundamentalForm F Y p (X p))
        (secondFundamentalForm F X p (Y p)) := by
  have h := ImmersionGlobalGaussTensor.native_gauss_tensor F hF Y X Y X
    hY hX hY hX p
  exact h

end SteklovLean.ImmersionGlobalGaussNumerator


