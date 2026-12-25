module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import SteklovLean.GenuineWeakW22

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.InvariantWeakLaplacian
end SteklovLean.InvariantWeakLaplacian
namespace SteklovLean.InvariantWeakLimitCarrier
end SteklovLean.InvariantWeakLimitCarrier
namespace SteklovLean.InvariantWeakW22
end SteklovLean.InvariantWeakW22
namespace SteklovLean.WeakCotangentTransition
end SteklovLean.WeakCotangentTransition

@[expose] public section

/-!
# Weak W22 compatibility for a supplied connection

The invariant weak `W²,²` carrier already stores a global scalar, its intrinsic
cotangent field, a symmetric covariant Hessian, and the raw first and second
coordinate readings.  The older compatible subspace ties the last two slots
together using the Christoffel field of a `C2Immersion`.

This module isolates the linear part of that construction.  A caller supplies
coordinate Christoffel coefficients `Gamma`; no immersion occurs in the
definitions or theorem signatures below.  The resulting subspace can therefore
be instantiated by the Levi--Civita coefficients of an arbitrary intrinsic
Riemannian metric.

No transformation, regularity, or metric-compatibility property of `Gamma` is
assumed here.  Those are geometric obligations of an eventual metric
instantiation.  What is proved here is the exact algebraic connection equation,
its linearity, and a canonical raw representative built from global first and
Hessian fields.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConnectionCompatibleWeakW22

open GenuineWeakW22 InvariantWeakW22 InvariantWeakLaplacian
open WeakCotangentTransition InvariantWeakLimitCarrier

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 300000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Coordinate Christoffel coefficients for every chart centre.  The two input
vectors and the output are expressed in the fixed model basis. -/
abbrev Coefficients := M → M → E → E → E


variable (Gamma : Coefficients (E := E) (M := M))
  (nu : Measure M) (A : WeakW22Atlas (M := M) I)


section WeightedCarrier

variable (mu : Measure E) [mu.IsAddHaarMeasure]
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)


end WeightedCarrier

section RawFromFields


end RawFromFields

end SteklovLean.ConnectionCompatibleWeakW22

section AxiomCheck


end AxiomCheck
