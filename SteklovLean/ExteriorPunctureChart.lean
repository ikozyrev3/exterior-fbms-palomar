module

public import SteklovLean.HorizontalConjugateMetric
public import SteklovLean.RegularEndHorizontalPeriod

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HuberOssermanBridge
end SteklovLean.HuberOssermanBridge

@[expose] public section

/-! # Turning an actual Euclidean exterior chart into a punctured-disk chart

The original Cartesian basis fixes the complex isometry. Composition with the
already proved Huber--Osserman reciprocal chart preserves the complete source
and gives exactly a punctured disk, C2 in both directions and with the actual
reciprocal conformal scale.
-/
noncomputable section
open Set
open scoped ContDiff Topology RealInnerProductSpace
namespace SteklovLean.ExteriorPunctureChart
open RegularEndGraph RegularEndHorizontalPeriod HorizontalConjugateMetric HuberOssermanBridge

/-- The complex identification using the original Euclidean Cartesian basis. -/
def baseComplex : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] ℂ :=
  (Complex.isometryOfOrthonormal polarCoordinateOrthonormalBasis).symm

/-- The complex coordinate reads the original two horizontal coordinates. -/
theorem baseComplex_apply (x : WithLp 2 (ℝ × ℝ)) :
    baseComplex x = (firstHorizontal x : ℂ) + (secondHorizontal x : ℂ) * Complex.I :=
  Complex.isometryOfOrthonormal_symm_apply polarCoordinateOrthonormalBasis x


end SteklovLean.ExteriorPunctureChart


