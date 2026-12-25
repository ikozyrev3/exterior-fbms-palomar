module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Carrier-level gluing at finitely many punctures

For a finite family of ends, the filled carrier has one new point for every
end, rather than the single point of `OnePoint M`.  This module constructs the
carrier `M ⊕ J`, the inverse puncture-chart readings, and the unique global
function obtained from a function on `M` and compatible full-disk extensions.

This is the value-gluing part of conformal compactification.  The topology,
smooth atlas, compactness and filled metric are separate subsequent steps.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Metric Set

namespace SteklovLean.FinitePunctureValueGluing

variable {M J A : Type*} [TopologicalSpace M]

/-- The carrier obtained by adjoining one labelled point for every end. -/
abbrev Filling := M ⊕ J

def ofOriginal (q : M) : Filling (M := M) (J := J) := Sum.inl q

def puncture (l : J) : Filling (M := M) (J := J) := Sum.inr l

theorem ofOriginal_injective :
    Function.Injective (ofOriginal : M → Filling (M := M) (J := J)) :=
  Sum.inl_injective

theorem puncture_injective :
    Function.Injective (puncture : J → Filling (M := M) (J := J)) :=
  Sum.inr_injective

theorem ofOriginal_ne_puncture (q : M) (l : J) : ofOriginal q ≠ puncture l :=
  Sum.inl_ne_inr

/-- The set-theoretic inverse of the filled chart: zero is sent to the new
labelled puncture and every nonzero point is read through the old end chart. -/
def filledChartInverse (p : J → OpenPartialHomeomorph M ℂ) (l : J) (z : ℂ) :
    Filling (M := M) (J := J) :=
  if z = 0 then puncture l else ofOriginal ((p l).symm z)

@[simp] theorem filledChartInverse_zero
    (p : J → OpenPartialHomeomorph M ℂ) (l : J) :
    filledChartInverse p l 0 = puncture l := by
  simp [filledChartInverse]

theorem filledChartInverse_of_ne
    (p : J → OpenPartialHomeomorph M ℂ) (l : J) {z : ℂ} (hz : z ≠ 0) :
    filledChartInverse p l z = ofOriginal ((p l).symm z) := by
  simp [filledChartInverse, hz]

/-- If the old chart has the claimed punctured-disk target, adjoining its
centre makes the inverse chart injective on the whole disk. -/
theorem filledChartInverse_injOn
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (l : J)
    (htarget : (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    Set.InjOn (filledChartInverse p l) (ball (0 : ℂ) (R l)) := by
  intro z hz w hw hzw
  by_cases hz0 : z = 0
  · subst z
    by_cases hw0 : w = 0
    · exact hw0.symm
    · simp [filledChartInverse, puncture, ofOriginal, hw0] at hzw
  · by_cases hw0 : w = 0
    · subst w
      simp [filledChartInverse, puncture, ofOriginal, hz0] at hzw
    · have hzmem : z ∈ (p l).target := by
        rw [htarget]
        exact ⟨hz, by simpa using hz0⟩
      have hwmem : w ∈ (p l).target := by
        rw [htarget]
        exact ⟨hw, by simpa using hw0⟩
      apply (p l).symm.injOn hzmem hwmem
      have hinl : (Sum.inl ((p l).symm z) : M ⊕ J) =
          Sum.inl ((p l).symm w) := by
        simpa [filledChartInverse, ofOriginal, hz0, hw0] using hzw
      exact Sum.inl.inj hinl


end SteklovLean.FinitePunctureValueGluing

section AxiomCheck

open SteklovLean.FinitePunctureValueGluing


end AxiomCheck
