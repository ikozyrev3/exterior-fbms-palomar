module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

/-! Separation of closed quotients, with compact fibers proved independently
of any geometric identification of the quotient. -/
noncomputable section
open Set Filter Topology
namespace SteklovLean.Realization.Finite

/-- A closed quotient of a Hausdorff space is Hausdorff when its fibers
are compact. Compactness separates the entire fibers, not just representatives. -/
theorem closedQuotient_t2Space {S Q : Type*} [TopologicalSpace S]
    [TopologicalSpace Q] [T2Space S] (q : S → Q) (hq : IsQuotientMap q)
    (hc : IsClosedMap q) (hk : ∀ y, IsCompact (q ⁻¹' {y})) : T2Space Q := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro y z hyz
  apply (Filter.disjoint_comap_iff hq.surjective).mp
  rw [hc.comap_nhds_eq hq.continuous y, hc.comap_nhds_eq hq.continuous z]
  apply SeparatedNhds.disjoint_nhdsSet
  apply SeparatedNhds.of_isCompact_isCompact (hk y) (hk z)
  rw [Set.disjoint_left]
  intro s hs ht
  change q s = y at hs
  change q s = z at ht
  exact hyz (hs.symm.trans ht)

/-- For compact Hausdorff source a closed quotient has compact fibers:
closedness of singleton images first supplies the needed closed fibers. -/
theorem compact_closedQuotient_t2Space {S Q : Type*} [TopologicalSpace S]
    [TopologicalSpace Q] [T2Space S] [CompactSpace S]
    (q : S → Q) (hq : IsQuotientMap q) (hc : IsClosedMap q) : T2Space Q := by
  apply closedQuotient_t2Space q hq hc
  intro y
  obtain ⟨s, rfl⟩ := hq.surjective y
  have hs : IsClosed ({q s} : Set Q) := by
    simpa only [Set.image_singleton] using hc {s} isClosed_singleton
  exact (hs.preimage hq.continuous).isCompact

end SteklovLean.Realization.Finite


