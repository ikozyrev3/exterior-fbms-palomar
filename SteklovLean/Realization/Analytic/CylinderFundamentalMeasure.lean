module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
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
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.IsLocallyClosed

@[expose] public section

/-! The real fundamental rectangle and the quotient cylinder have the same
length measure. Endpoints are handled by equality of restricted measures. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set
local instance localInstance_8cd46866_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def cylinderQuotientProjection (p : ℝ×ℝ) : ℝ×AddCircle (2*Real.pi) :=
  (p.1,(p.2 : AddCircle (2*Real.pi)))

theorem measurable_cylinderQuotientProjection : Measurable cylinderQuotientProjection := by
  exact measurable_fst.prodMk (AddCircle.measurable_mk'.comp measurable_snd)

theorem map_cylinder_fundamental_rectangle (S : Set ℝ) (θ0 : ℝ) :
    Measure.map cylinderQuotientProjection
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (S×ˢ(Icc θ0 (θ0+2*Real.pi))))=
      (volume.restrict S).prod (volume : Measure (AddCircle (2*Real.pi))) := by
  have hp := (MeasurePreserving.id (volume.restrict S)).prod
    (AddCircle.measurePreserving_mk (2*Real.pi) θ0)
  have hi : (volume : Measure ℝ).restrict (Ioc θ0 (θ0+2*Real.pi))=
      volume.restrict (Icc θ0 (θ0+2*Real.pi)) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [hi,Measure.prod_restrict] at hp
  exact hp.map_eq

theorem cylinder_fundamental_rectangle_integral (S : Set ℝ) (θ0 : ℝ)
    (F : ℝ×AddCircle (2*Real.pi) → ℝ) (hF : Measurable F) :
    (∫ p in S×ˢ(Icc θ0 (θ0+2*Real.pi)), F (cylinderQuotientProjection p)
      ∂(volume : Measure ℝ).prod volume)=
      ∫ p, F p ∂(volume.restrict S).prod (volume : Measure (AddCircle (2*Real.pi))) := by
  have h := integral_map (μ := (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (S×ˢ(Icc θ0 (θ0+2*Real.pi)))))
    measurable_cylinderQuotientProjection.aemeasurable hF.aestronglyMeasurable
  rw [map_cylinder_fundamental_rectangle] at h
  exact h.symm

theorem cylinder_fundamental_rectangle_integrable (S : Set ℝ) (θ0 : ℝ)
    (F : ℝ×AddCircle (2*Real.pi) → ℝ) (hF : Measurable F) :
    IntegrableOn (fun p => F (cylinderQuotientProjection p)) (S×ˢ(Icc θ0 (θ0+2*Real.pi)))
      ((volume : Measure ℝ).prod volume) ↔
      Integrable F ((volume.restrict S).prod (volume : Measure (AddCircle (2*Real.pi)))) := by
  have h := integrable_map_measure (μ := (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (S×ˢ(Icc θ0 (θ0+2*Real.pi)))))
    hF.aestronglyMeasurable measurable_cylinderQuotientProjection.aemeasurable
  rw [map_cylinder_fundamental_rectangle] at h
  exact h.symm

end Steklov.Realization.Analytic
