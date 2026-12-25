module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import SteklovLean.MazetMendesParametrization
public import SteklovLean.Realization.Finite.ScaledHolderNorm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
open MazetMendesParametrization (Ambient)

/-- Exact transport between two positive physical scales, on the actual
open carrier and with all within-domain jets retained. -/
theorem open_scaledHolder_inverse_dilation {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) (u : E → F) {a r α : ℝ} {k : ℕ}
    (ha : 0 < a) (hr : 0 < r) (hu : MemScaledHolder S k α r u) :
    let T := (fun y : E => a⁻¹ • y) ⁻¹' S
    let v := fun y : E => u (a⁻¹ • y)
    MemScaledHolder T k α (a*r) v ∧
      scaledHolderNorm T k α (a*r) v = scaledHolderNorm S k α r u := by
  intro T v
  have hT : IsOpen T := hS.preimage (continuous_const.smul continuous_id)
  let P := (fun x : E => r • x) ⁻¹' S
  let Q := (fun x : E => (a*r) • x) ⁻¹' T
  have he : P = Q := by
    ext x
    change r • x ∈ S ↔ a⁻¹ • ((a*r) • x) ∈ S
    rw [smul_smul,show a⁻¹*(a*r) = r by field_simp,]
  have hf : (fun x : E => u (r • x)) = fun x => v ((a*r) • x) := by
    funext x
    dsimp [v]
    rw [smul_smul,show a⁻¹*(a*r) = r by field_simp]
  have hunit := (memScaledHolder_dilation_iff S hS.uniqueDiffOn u hr k α).2 hu
  change MemScaledHolder P k α 1 (fun x => u (r • x)) at hunit
  rw [he,hf] at hunit
  have hv := (memScaledHolder_dilation_iff T hT.uniqueDiffOn v (mul_pos ha hr) k α).1 hunit
  refine ⟨hv,?_⟩
  have h1 := scaledHolderNorm_dilation S hS.uniqueDiffOn u hr k α hu
  have h2 := scaledHolderNorm_dilation T hT.uniqueDiffOn v (mul_pos ha hr) k α hv
  change scaledHolderNorm P k α 1 (fun x => u (r • x)) = _ at h1
  change scaledHolderNorm Q k α 1 (fun x => v ((a*r) • x)) = _ at h2
  rw [he,hf] at h1
  exact h2.symm.trans h1


end SteklovLean.Realization.Finite.BridgeScale


