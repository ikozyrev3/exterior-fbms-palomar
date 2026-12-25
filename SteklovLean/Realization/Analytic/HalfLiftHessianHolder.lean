module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.HoleClosedAnnulusPoissonSource
public import SteklovLean.Realization.Analytic.HolePhysicalPoissonSource
public import SteklovLean.Realization.Analytic.RealPolarCoordinateAlgebra

@[expose] public section

/-! Joint physical-distance Holder estimate of the actual full half-lift
Hessian on the closed punctured annulus, including corner pairs. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4e108180_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem realProd_dist_le_complex_dist (p q : ℝ×ℝ) :
    dist p q≤dist (Complex.equivRealProdCLM.symm p) (Complex.equivRealProdCLM.symm q) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  have h := Complex.equivRealProd_apply_le (Complex.equivRealProdCLM.symm (p-q))
  exact h

theorem holePhysicalAnnulusPoint_eq_encodeScaledPolar {R : ℝ} (hR : 0<R)
    (r : HoleClosedRadialInterval) (x : ℝ) :
    (holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi)))).val=
      Complex.equivRealProdCLM.symm (R • realPolarPoint r.val x) := by
  change holePolarPoint R r.val (x : AddCircle (2*Real.pi))=_
  apply Complex.ext
  · change R*r.val*circleCosine (2*Real.pi) 1 (x : AddCircle (2*Real.pi))=R*(r.val*Real.cos x)
    rw [circleFirstCosine_real]
    ring
  · change R*r.val*circleSine (2*Real.pi) 1 (x : AddCircle (2*Real.pi))=R*(r.val*Real.sin x)
    rw [circleFirstSine_real]
    ring


end Steklov.Realization.Analytic
