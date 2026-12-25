module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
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
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- A smooth fixed-parameter slice has the genuine joint derivative
restricted to its spatial directions. -/
theorem scaledLog_spatialSlice_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : E × ℝ → F) (x : E) (r : ℝ) (n : ℕ)
    (hβ : ContDiffAt ℝ ∞ β (x,r)) :
    iteratedFDeriv ℝ n (fun y : E => β (y,r)) x =
      (iteratedFDeriv ℝ n β (x,r)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let a : E × ℝ := (0,r)
  have ha : a+L x = (x,r) := by simp [a,L]
  obtain ⟨V,hV,hβV⟩ := hβ.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
  let W := (fun y => a+L y) ⁻¹' U
  have hW : IsOpen W := hU.preimage (continuous_const.add L.continuous)
  have hxW : x ∈ W := by change a+L x ∈ U; rwa [ha]
  have hf : ContDiffOn ℝ (n : ℕ∞ω) (fun z => β (a+z)) ((fun z => a+z) ⁻¹' U) :=
    (hβV.mono hUV).comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h => h)
  have hO : IsOpen ((fun z : E × ℝ => a+z) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hxO : L x ∈ (fun z : E × ℝ => a+z) ⁻¹' U := hxW
  have h := L.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn hW.uniqueDiffOn hxO le_rfl
  change iteratedFDerivWithin ℝ n (fun y => β (a+L y)) W x = _ at h
  rw [iteratedFDerivWithin_of_isOpen n hW hxW,iteratedFDerivWithin_of_isOpen n hO hxO] at h
  change iteratedFDeriv ℝ n (fun y => β (a+L y)) x = _ at h
  have he : (fun y : E => β (a+L y)) = fun y => β (y,r) := by funext y; congr 1; simp [a,L]
  rw [he,iteratedFDeriv_comp_add_left] at h
  simpa [a,L] using h


end SteklovLean.Realization.Finite.BridgeScale


