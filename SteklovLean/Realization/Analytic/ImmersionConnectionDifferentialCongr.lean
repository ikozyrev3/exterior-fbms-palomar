module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.ImmersionExtrinsicConnection

@[expose] public section

/-! Induced connections depend on the actual immersion differential.
This permits translating an immersion without choosing a new connection
or assuming that it agrees with the old one. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold Bundle
namespace Steklov.Realization.Analytic
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionGaussFormula SteklovLean.ImmersionExtrinsicConnection
open SteklovLean.ImmersionLeviCivita

variable (F G : C2Immersion 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ))


theorem immersion_tangentialLift_congr
    (h : ∀ p, ambientDifferential F p=ambientDifferential G p) (p : ℝ × ℝ) :
    tangentialLift F p=tangentialLift G p := by
  ext z
  apply SteklovLean.ImmersionDifferentialInjective.ambientDifferential_injective F p
  rw [ambientDifferential_tangentialLift,h p,ambientDifferential_tangentialLift]
  simp only [tangentComponent,tangentImage,h p]

theorem immersion_pushforwardDifferential_congr
    (h : ∀ p, ambientDifferential F p=ambientDifferential G p) (Y : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    ambientPushforwardDifferential F Y p=ambientPushforwardDifferential G Y p := by
  have hh : ambientPushforward F Y=ambientPushforward G Y := by
    funext q
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] Ambient3 => L (Y q)) (h q)
  unfold ambientPushforwardDifferential
  rw [hh]

theorem immersion_inducedLeviConnection_congr
    (h : ∀ p, ambientDifferential F p=ambientDifferential G p) {p : ℝ × ℝ} {Y : ℝ × ℝ → ℝ × ℝ}
    (hY : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent
      (fun q => (⟨q,Y q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) p) :
    inducedLeviConnection F Y p=inducedLeviConnection G Y p := by
  rw [inducedLeviConnection_eq_extrinsic_at F hY,inducedLeviConnection_eq_extrinsic_at G hY]
  change extrinsicTangentDerivative F Y p=extrinsicTangentDerivative G Y p
  unfold extrinsicTangentDerivative
  rw [immersion_tangentialLift_congr F G h,immersion_pushforwardDifferential_congr F G h]

end Steklov.Realization.Analytic
