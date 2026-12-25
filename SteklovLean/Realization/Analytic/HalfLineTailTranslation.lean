module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Exact translations and finite/tail splitting for the real half-line.
Integrability is always stated explicitly; no improper-integral convention is
used to infer a splitting identity for a nonintegrable function. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set

theorem halfLine_indicator_translation (f : ℝ → ℝ) (a : ℝ) :
    (fun x => (Ioi a).indicator f (a+x)) =
      (Ioi (0 : ℝ)).indicator (fun x => f (a+x)) := by
  funext x
  have hx : a<a+x ↔ 0<x := by constructor <;> intro h <;> linarith
  simp only [Set.indicator_apply,Set.mem_Ioi,hx]

theorem integral_halfLine_translation (f : ℝ → ℝ) (a : ℝ) :
    (∫ x : ℝ in Ioi 0, f (a+x)) = ∫ s : ℝ in Ioi a, f s := by
  rw [← integral_indicator measurableSet_Ioi, ← halfLine_indicator_translation]
  rw [integral_add_left_eq_self,integral_indicator measurableSet_Ioi]

theorem integrable_halfLine_translation {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    IntegrableOn (fun x => f (a+x)) (Ioi 0) ↔ IntegrableOn f (Ioi a) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).integrable_comp (g := (Ioi a).indicator f)
    (hf.aestronglyMeasurable.indicator (s := Ioi a) measurableSet_Ioi)
  change Integrable (fun x => (Ioi a).indicator f (a+x)) volume ↔
    Integrable ((Ioi a).indicator f) volume at h
  rw [halfLine_indicator_translation,integrable_indicator_iff measurableSet_Ioi,
    integrable_indicator_iff measurableSet_Ioi] at h
  exact h


end Steklov.Realization.Analytic
