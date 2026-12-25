module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreOperatorReading
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection
public import SteklovLean.Realization.Analytic.RealPolarCoordinateAlgebra

@[expose] public section

/-! Exact actual native collar Jacobi operator in polar physical centre
coordinates, using the constructed joint geometric coefficient Sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_24112079_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeDyadicPhysicalCoordinates_real (s : ℝ) (x : Icc (1 : ℝ) 2) (θ : ℝ) :
    holeDyadicPhysicalCoordinates s (x,(θ : AddCircle (2*Real.pi)))=realPolarPoint (s*x.val) θ := by
  unfold holeDyadicPhysicalCoordinates realPolarPoint
  rw [circleFirstCosine_real,circleFirstSine_real]


end Steklov.Realization.Analytic
