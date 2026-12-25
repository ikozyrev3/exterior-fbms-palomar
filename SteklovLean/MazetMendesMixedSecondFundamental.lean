module

public import SteklovLean.MazetMendesSecondFundamentalForm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionInducedMetric
end SteklovLean.HigherCodimensionImmersionInducedMetric
namespace SteklovLean.HigherCodimensionImmersionNormalProjection
end SteklovLean.HigherCodimensionImmersionNormalProjection
namespace SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
end SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.MazetMendesMixedSecondFundamental
open MazetMendesProfiles MazetMendesParametrization MazetMendesHalfCylinder
open MazetMendesLocalThickening
open MazetMendesSecondFundamentalForm MazetMendesManifoldDifferential
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open FraserSargentProperEmbedding (HalfCylinder)

def mixedVector (α t θ : ℝ) : Ambient := WithLp.toLp 2
  ![-radialVelocity α t * Real.sin θ,radialVelocity α t * Real.cos θ,0]

theorem time_angle_derivative (α t θ : ℝ) :
    HasDerivAt (fun s => timeVector α t s) (mixedVector α t θ) θ := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (Real.hasDerivAt_cos θ).const_mul (radialVelocity α t) using 1 <;>
      first | rfl | simp
  · exact (Real.hasDerivAt_sin θ).const_mul _
  · exact hasDerivAt_const θ _

theorem mixedVector_eq_tangent (α t θ : ℝ) (hr : radius α t ≠ 0) :
    mixedVector α t θ = (radialVelocity α t / radius α t) • angleVector α t θ := by
  ext i
  fin_cases i <;> simp [mixedVector,angleVector,angleCoordinates] <;> field_simp

theorem fderiv_timeReading_angle (α : ℝ) (x : Model2) :
    fderiv ℝ (fun y : Model2 => timeVector α (y 0) (y 1)) x (EuclideanSpace.single 1 1) =
      mixedVector α (x 0) (x 1) := by
  have hf := (differentiableAt_timeReading α x).hasFDerivAt
  have he : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![x 0,s] : Model2))
      (EuclideanSpace.single 1 1) (x 1) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using hasDerivAt_const (x 1) (x 0)
    · exact hasDerivAt_id (x 1)
  have hx : (WithLp.toLp 2 ![x 0,x 1] : Model2) = x := by ext i; fin_cases i <;> rfl
  have hf2 : HasFDerivAt (fun y : Model2 => timeVector α (y 0) (y 1))
      (fderiv ℝ (fun y : Model2 => timeVector α (y 0) (y 1)) x)
      (WithLp.toLp 2 ![x 0,x 1]) := by rw [hx]; exact hf
  have h := hf2.comp_hasDerivAt (x 1) he
  have h' : HasDerivAt (fun s => timeVector α (x 0) s)
      (fderiv ℝ (fun y : Model2 => timeVector α (y 0) (y 1)) x (EuclideanSpace.single 1 1)) (x 1) := h
  exact h'.unique (time_angle_derivative α (x 0) (x 1))

theorem readingHessian_mixed (α : ℝ) (x : Model2) (hx : x ∈ range (𝓡∂ 2)) :
    fderivWithin ℝ (fun y : Model2 => fderiv ℝ (reading α) y (EuclideanSpace.single 0 1))
      (range (𝓡∂ 2)) x (EuclideanSpace.single 1 1) = mixedVector α (x 0) (x 1) := by
  have hfirst : Set.EqOn
      (fun y : Model2 => fderiv ℝ (reading α) y (EuclideanSpace.single 0 1))
      (fun y : Model2 => timeVector α (y 0) (y 1)) (range (𝓡∂ 2)) := by
    intro y _
    change fderiv ℝ (fun z : Model2 => position α (z 0) (z 1)) y (EuclideanSpace.single 0 1) = _
    simpa using reading_fderiv α y (EuclideanSpace.single 0 1)
  rw [fderivWithin_congr' hfirst hx,
    fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn x hx) (differentiableAt_timeReading α x)]
  exact fderiv_timeReading_angle α x

variable (α : ℝ) (hα : 0 ≤ α) (hα1 : α < Real.pi/2) (p : HalfCylinder 0)
local notation "x" => extChartAt (𝓡∂ 2) p p


end SteklovLean.MazetMendesMixedSecondFundamental


