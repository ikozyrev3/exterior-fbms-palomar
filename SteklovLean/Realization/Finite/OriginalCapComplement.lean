module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.FinitePhysicalBoundaryCaps
public import SteklovLean.FinitePunctureValueGluing

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.PhysicalBoundaryCapHausdorff
end SteklovLean.PhysicalBoundaryCapHausdorff
namespace SteklovLean.Realization.Finite.LiftedCapInteriorCompatibility
end SteklovLean.Realization.Finite.LiftedCapInteriorCompatibility

@[expose] public section

/-! Exact recovery of the original carrier inside its genuine capped filling. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite
open FinitePunctureValueGluing

/-- The literal old carrier of a puncture filling is exactly the complement of
the actual labelled added points, independently of its chosen topology. -/
theorem filling_original_range_eq_compl_punctures {M J : Type*} :
    range (ofOriginal : M → Filling (M := M) (J := J)) =
      (range (puncture : J → Filling (M := M) (J := J)))ᶜ := by
  ext q
  cases q <;> simp [ofOriginal,puncture]

namespace CapComplement
open PhysicalBoundaryCapPushout PhysicalBoundaryCapHausdorff FinitePhysicalBoundaryCaps
open LiftedCapInteriorCompatibility
universe u
variable {B N : Type u} [TopologicalSpace B] [TopologicalSpace N] {b : ℕ}
  (R : Fin b → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,N)) (hi : Function.Injective i)

include hi


end CapComplement
end SteklovLean.Realization.Finite


