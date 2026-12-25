module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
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
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.NormalizedWalkComponents
end SteklovLean.Realization.Finite.NormalizedWalkComponents
namespace SteklovLean.Realization.Finite.PhysicalBoundaryNormalization
end SteklovLean.Realization.Finite.PhysicalBoundaryNormalization
namespace SteklovLean.Realization.Finite.PhysicalBoundaryWalk
end SteklovLean.Realization.Finite.PhysicalBoundaryWalk
namespace SteklovLean.Realization.Finite.PhysicalCycleReversal
end SteklovLean.Realization.Finite.PhysicalCycleReversal
namespace SteklovLean.Realization.Finite.PhysicalGraphDarts
end SteklovLean.Realization.Finite.PhysicalGraphDarts
namespace SteklovLean.Realization.Finite.PhysicalWalkCircle
end SteklovLean.Realization.Finite.PhysicalWalkCircle
namespace SteklovLean.Realization.Finite.PhysicalWalkReversal
end SteklovLean.Realization.Finite.PhysicalWalkReversal
namespace SteklovLean.Realization.Finite.StageEdgePairing
end SteklovLean.Realization.Finite.StageEdgePairing
namespace SteklovLean.Realization.Finite.UnorientedPhysicalWalks
end SteklovLean.Realization.Finite.UnorientedPhysicalWalks

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace SteklovLean.Realization.Finite.NormalizedWalkCircle
open PhysicalGraphDarts PhysicalBoundaryWalk PhysicalBoundaryNormalization
  StageEdgePairing NormalizedWalkComponents PhysicalWalkCircle UnorientedPhysicalWalks
  PhysicalCycleReversal PhysicalWalkReversal

variable {J : Type*} [Finite J]


omit [Finite J] in
/-- If two injective paths meet only at their common join and, possibly, at
their two outer endpoints, their concatenation is injective modulo those
outer endpoints. -/
theorem path_trans_eq_implies_same_or_outer_endpoints
    {M : Type*} [TopologicalSpace M] {x y z : M}
    (γ : Path x y) (δ : Path y z) (hγ : Function.Injective γ) (hδ : Function.Injective δ)
    (hmeet : ∀ t s, γ t = δ s → (t = 1 ∧ s = 0) ∨ (t = 0 ∧ s = 1))
    (t s : unitInterval) (heq : (γ.trans δ) t = (γ.trans δ) s) :
    t = s ∨ (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0) := by
  have htmem : t.val ∈ Icc (0:ℝ) 1 := by simpa [unitInterval] using t.property
  have hsmem : s.val ∈ Icc (0:ℝ) 1 := by simpa [unitInterval] using s.property
  by_cases ht : t.val ≤ (1:ℝ)/2
  · by_cases hs : s.val ≤ (1:ℝ)/2
    · let t' : unitInterval := ⟨2*t.val,⟨by nlinarith [htmem.1],by nlinarith [ht]⟩⟩
      let s' : unitInterval := ⟨2*s.val,⟨by nlinarith [hsmem.1],by nlinarith [hs]⟩⟩
      have htrans := heq
      rw [Path.trans_apply γ δ t,Path.trans_apply γ δ s] at htrans
      simp only [dif_pos ht,dif_pos hs] at htrans
      have hγ' : γ t' = γ s' := by simpa [t',s'] using htrans
      have hts : t' = s' := hγ hγ'
      left
      apply Subtype.ext
      have hv := congrArg Subtype.val hts
      dsimp [t',s'] at hv
      linarith
    · let t' : unitInterval := ⟨2*t.val,⟨by nlinarith [htmem.1],by nlinarith [ht]⟩⟩
      have hsmid : (1:ℝ)/2 < s.val := lt_of_not_ge hs
      let s' : unitInterval := ⟨2*s.val-1,⟨by nlinarith [hsmid],by nlinarith [hsmem.2]⟩⟩
      have htrans := heq
      rw [Path.trans_apply γ δ t,Path.trans_apply γ δ s] at htrans
      simp only [dif_pos ht,dif_neg hs] at htrans
      have hcross : γ t' = δ s' := by simpa [t',s'] using htrans
      rcases hmeet t' s' hcross with ⟨ht1,hs0⟩ | ⟨ht0,hs1⟩
      · left
        apply Subtype.ext
        have hv1 : 2*t.val=1 := by simpa [t'] using congrArg Subtype.val ht1
        have hv2 : 2*s.val-1=0 := by simpa [s'] using congrArg Subtype.val hs0
        linarith
      · have ht0' : t=0 := by
          have hv := congrArg Subtype.val ht0
          dsimp [t'] at hv
          have hval : t.val = (0:ℝ) := by nlinarith [hv]
          exact Subtype.ext hval
        have hs1' : s=1 := by
          have hv := congrArg Subtype.val hs1
          dsimp [s'] at hv
          have hval : s.val = (1:ℝ) := by nlinarith [hv]
          exact Subtype.ext hval
        exact Or.inr (Or.inl ⟨ht0',hs1'⟩)
  · by_cases hs : s.val ≤ (1:ℝ)/2
    · have htmid : (1:ℝ)/2 < t.val := lt_of_not_ge ht
      let t' : unitInterval := ⟨2*t.val-1,⟨by nlinarith [htmid],by nlinarith [htmem.2]⟩⟩
      let s' : unitInterval := ⟨2*s.val,⟨by nlinarith [hsmem.1],by nlinarith [hs]⟩⟩
      have htrans := heq.symm
      rw [Path.trans_apply γ δ s,Path.trans_apply γ δ t] at htrans
      simp only [dif_pos hs,dif_neg ht] at htrans
      have hcross : γ s' = δ t' := by simpa [t',s'] using htrans
      rcases hmeet s' t' hcross with ⟨hs1,ht0⟩ | ⟨hs0,ht1⟩
      · left
        apply Subtype.ext
        have hv1 : 2*s.val=1 := by simpa [s'] using congrArg Subtype.val hs1
        have hv2 : 2*t.val-1=0 := by simpa [t'] using congrArg Subtype.val ht0
        linarith
      · have ht1' : t=1 := by
          have hv := congrArg Subtype.val ht1
          dsimp [t'] at hv
          have hval : t.val = (1:ℝ) := by nlinarith [hv]
          exact Subtype.ext hval
        have hs0' : s=0 := by
          have hv := congrArg Subtype.val hs0
          dsimp [s'] at hv
          have hval : s.val = (0:ℝ) := by nlinarith [hv]
          exact Subtype.ext hval
        exact Or.inr (Or.inr ⟨ht1',hs0'⟩)
    · have htmid : (1:ℝ)/2 < t.val := lt_of_not_ge ht
      have hsmid : (1:ℝ)/2 < s.val := lt_of_not_ge hs
      let t' : unitInterval := ⟨2*t.val-1,⟨by nlinarith [htmid],by nlinarith [htmem.2]⟩⟩
      let s' : unitInterval := ⟨2*s.val-1,⟨by nlinarith [hsmid],by nlinarith [hsmem.2]⟩⟩
      have htrans := heq
      rw [Path.trans_apply γ δ t,Path.trans_apply γ δ s] at htrans
      simp only [dif_neg ht,dif_neg hs] at htrans
      have hδ' : δ t' = δ s' := by simpa [t',s'] using htrans
      have hts : t' = s' := hδ hδ'
      left
      apply Subtype.ext
      have hv := congrArg Subtype.val hts
      dsimp [t',s'] at hv
      linarith


end SteklovLean.Realization.Finite.NormalizedWalkCircle


