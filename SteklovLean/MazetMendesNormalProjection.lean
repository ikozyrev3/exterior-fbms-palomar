module

public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.MazetMendesSecondDerivatives
public import SteklovLean.MazetMendesUnitNormal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionCoordinates
end SteklovLean.HigherCodimensionImmersionCoordinates
namespace SteklovLean.HigherCodimensionImmersionInducedMetric
end SteklovLean.HigherCodimensionImmersionInducedMetric
namespace SteklovLean.HigherCodimensionImmersionNormalProjection
end SteklovLean.HigherCodimensionImmersionNormalProjection
namespace SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
end SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric
namespace SteklovLean.MazetMendesManifoldDifferential
end SteklovLean.MazetMendesManifoldDifferential

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.MazetMendesNormalProjection
open MazetMendesProfiles MazetMendesParametrization MazetMendesSecondDerivatives
open MazetMendesUnitNormal MazetMendesManifoldDifferential
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionPullbackMetric
open FraserSargentProperEmbedding (HalfCylinder)

/-- Actual Hessian vector decomposes into tangential and normal pieces. -/
theorem secondVector_decomposition (α t θ : ℝ) (hr : radius α t ≠ 0) :
    secondVector α t θ = (radialVelocity α t / radius α t) • timeVector α t θ -
      scale α • normal α t θ := by
  ext i
  fin_cases i <;> simp [secondVector,secondCoordinates,timeVector,timeCoordinates,normal]
  · field_simp
    nlinarith [congrArg (fun x : ℝ => x * Real.cos θ) (conformal_identity α t)]
  · field_simp
    nlinarith [congrArg (fun x : ℝ => x * Real.sin θ) (conformal_identity α t)]
  · ring

variable (α : ℝ) (hα : 0 ≤ α) (hα1 : α < Real.pi/2) (p : HalfCylinder 0)
local notation "x" => extChartAt (𝓡∂ 2) p p


end SteklovLean.MazetMendesNormalProjection


