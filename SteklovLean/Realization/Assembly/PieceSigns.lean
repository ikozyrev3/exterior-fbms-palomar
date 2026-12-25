module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.DoublingReferenceTheorem
public import SteklovLean.Realization.Analytic.StackingInstance

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale
namespace SteklovLean.Realization.Finite.FreeBoundary
end SteklovLean.Realization.Finite.FreeBoundary
namespace SteklovLean.Realization.Finite.InitialError
end SteklovLean.Realization.Finite.InitialError
namespace SteklovLean.Realization.Flux
end SteklovLean.Realization.Flux

@[expose] public section

/-! **The signs of the normals of the pieces**, and `PiecesOn.exists_height` for the doublings (also of genus zero) and for the stackings. Doublings: the normals of the two sheets are opposite. Stackings: the signs of the sheets alternate, and so do the signs of the necks between them. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local instance localInstance_6ebbd79b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem endSign_sq (r : Bool) : endSign r * endSign r = 1 := by cases r <;> simp [endSign]

theorem doubling_signs (n : ℕ) (p : Fin n × Bool) : endSign (doublingEquiv n p).1 * endSign p.2 = 1 := endSign_sq p.2

/-- The sign of the sheet `i` of a stacking. -/
def stackSign {m : ℕ} (i : Fin (m + 2)) : ℝ := (-1) ^ i.val

theorem stackEnds_first {n : ℕ → ℕ} {m : ℕ} (p : StackBridge n m × Bool) : (stackEnds n m p).1 = Analytic.endSheet p := by
  have h := endSheet_stackEnds_symm (n := n) (m := m) (stackEnds n m p)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

theorem stacking_signs {n : ℕ → ℕ} {m : ℕ} (p : StackBridge n m × Bool) : stackSign (stackEnds n m p).1 * endSign p.2 = -(-1 : ℝ) ^ p.1.1.val := by
  rw [stackEnds_first]
  obtain ⟨e, r⟩ := p
  cases r
  · simp [stackSign, Analytic.endSheet, endSign]
  · simp [stackSign, Analytic.endSheet, endSign, pow_succ]


end Steklov.Realization.Nonlinear
