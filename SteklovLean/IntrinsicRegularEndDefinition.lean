module

public import Mathlib.Topology.MetricSpace.Contracting
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.PolarTailDerivatives

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Intrinsic regular ends

This file gives a literal geometric encoding of Definition 9.1 in the pinned
conformal version of Paper 1.  An end chart is an actual smooth
`OpenPartialHomeomorph` from a subset of the Riemannian surface onto a punctured
disk.  Its missing centre is required to lie at infinity.  The physical metric
is conformal in that chart, and the induced cylindrical conformal factor has
the stated multiplicity asymptotic with uniform exponential bounds after every
mixed `(t, theta)` derivative.

The older `IntrinsicRegularEnd` module contains scalar consequences of a
supplied factor.  The structure below supplies the geometric object that was
deliberately absent there.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Filter Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold RealInnerProductSpace Topology

namespace SteklovLean.IntrinsicRegularEndDefinition

open HuberOssermanBridge PolarTailDerivatives

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

/-- The open real cylinder tail used by the lifted `(t, theta)` coordinate. -/
def cylinderTail (t₀ : ℝ) : Set (ℝ × ℝ) := {x | t₀ < x.1}

/-- The missing centre of one puncture chart lies at infinity: every physical
point has a neighbourhood staying a positive puncture-radius away from zero.
This is the one-end specialization of
`FinitePunctureHausdorff.PuncturesLieAtInfinity`. -/
def PunctureLiesAtInfinity {M : Type*} [TopologicalSpace M]
    (p : OpenPartialHomeomorph M ℂ) (R : ℝ) : Prop :=
  ∀ q, ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
    ∃ U : Set M, IsOpen U ∧ q ∈ U ∧
      ∀ q' ∈ U, q' ∈ p.source → δ ≤ ‖p q'‖

/-- A scalar error is `O(exp (-epsilon t))` after every mixed cylindrical
derivative.  The constants may depend on the two derivative orders, while the
decay rate is the single rate in the article.  Smoothness is stated separately
so that the default value of `iteratedDeriv` at a nonsmooth point cannot make
the estimates vacuous. -/
structure DerivativeControlledExponentialDecay
    (t₀ ε : ℝ) (error : ℝ → ℝ → ℝ) : Prop where
  rate_pos : 0 < ε
  smooth : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ error x.1 x.2) (cylinderTail t₀)
  bound : ∀ k l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, t₀ < t → ∀ θ : ℝ,
      |mixedPartial error k l t θ| ≤ C * Real.exp (-ε * t)

/-- The conformal factor on the cylinder obtained from a puncture-coordinate
factor `mu`: since `zeta = exp (-(t+i theta))`, the Euclidean factor contributes
`|d zeta|^2 = exp (-2t) (dt^2+dtheta^2)`. -/
def cylinderMetricFactor (μ : ℂ → ℝ) (t θ : ℝ) : ℝ :=
  μ (cylinderPunctureCoord t θ) * Real.exp (-2 * t)


/-- Full geometric data asserting that `E` is an intrinsic regular end in the
sense of Definition 9.1 of the conformal paper.

The punctured-disk chart is a genuine smooth coordinate on `E`; `atInfinity`
prevents its missing centre from being a finite point of the original surface.
The field `metric_conformal` is the tensor identity `g = mu |d zeta|^2`.
Consequently `cylinderMetricFactor mu` is exactly the coefficient of
`dt^2+dtheta^2`.  The last two fields state the multiplicity asymptotic and its
preservation under every mixed derivative. -/
structure Data {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (E : Set M) where
  multiplicity : ℕ
  multiplicity_pos : 0 < multiplicity
  t₀ : ℝ
  chart : OpenPartialHomeomorph M ℂ
  chart_source : chart.source = E
  chart_target : chart.target = ball (0 : ℂ) (Real.exp (-t₀)) \ {0}
  chart_smooth : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
    chart chart.source
  chart_symm_smooth : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
    chart.symm chart.target
  atInfinity : PunctureLiesAtInfinity chart (Real.exp (-t₀))
  punctureFactor : ℂ → ℝ
  punctureFactor_pos : ∀ z ∈ chart.target, 0 < punctureFactor z
  punctureFactor_smooth : ContDiffOn ℝ ∞ punctureFactor chart.target
  metric_conformal : ∀ q, q ∈ E → ∀ v w : TangentSpace (𝓡∂ 2) q,
    g.inner q v w = punctureFactor (chart q) *
      inner ℝ (mvfderiv (𝓡∂ 2) chart q v)
        (mvfderiv (𝓡∂ 2) chart q w)
  leadingConstant : ℝ
  leadingConstant_pos : 0 < leadingConstant
  decayRate : ℝ
  relativeError : ℝ → ℝ → ℝ
  factor_asymptotic : ∀ t, t₀ < t → ∀ θ,
    cylinderMetricFactor punctureFactor t θ =
      leadingConstant * Real.exp (2 * (multiplicity : ℝ) * t) *
        (1 + relativeError t θ)
  relativeError_decay :
    DerivativeControlledExponentialDecay t₀ decayRate relativeError


namespace Data

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
    (fun q : M ↦ TangentSpace (𝓡∂ 2) q)}
  {E : Set M} (D : Data g E)


end Data

end SteklovLean.IntrinsicRegularEndDefinition

section AxiomCheck

open SteklovLean.IntrinsicRegularEndDefinition


end AxiomCheck
