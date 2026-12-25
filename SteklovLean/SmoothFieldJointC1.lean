module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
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
public import Mathlib.Analysis.ODE.ExistUnique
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
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold

@[expose] public section

/-! Joint C1 regularity of the actual constructed local flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldJointC1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous partial derivatives on an open product-domain give the
full strict derivative, with its explicit initial-data/time decomposition. -/
theorem joint_strict_derivative {α : E × ℝ → E} {J : E × ℝ → E →L[ℝ] E}
    {V : E × ℝ → E} {W : Set (E × ℝ)} (hW : IsOpen W)
    (hJ : ContinuousOn J W) (hV : ContinuousOn V W)
    (hx : ∀ p ∈ W, HasFDerivAt (fun x => α (x, p.2)) (J p) p.1)
    (ht : ∀ p ∈ W, HasDerivAt (fun t => α (p.1, t)) (V p) p.2)
    {p : E × ℝ} (hp : p ∈ W) :
    HasStrictFDerivAt α ((J p).coprod (toSpanSingleton ℝ (V p))) p := by
  have hv : ContinuousOn (fun p => toSpanSingleton ℝ (V p)) W :=
    (toSpanSingletonLIE ℝ E).continuous.comp_continuousOn hV
  apply hasStrictFDerivAt_uncurry_coprod
    (f := fun x t => α (x, t)) (f₁ := fun x t => J (x, t))
    (f₂ := fun x t => toSpanSingleton ℝ (V (x, t)))
  · filter_upwards [hW.mem_nhds hp] with q hq
    exact hx q hq
  · filter_upwards [hW.mem_nhds hp] with q hq
    exact (ht q hq).hasFDerivAt
  · exact hJ.continuousAt (hW.mem_nhds hp)
  · exact hv.continuousAt (hW.mem_nhds hp)


end SteklovLean.SmoothFieldJointC1

namespace SteklovLean.RiemannianSmoothChristoffel
open Bundle Manifold Module ClosableManifold
open scoped Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

end SteklovLean.RiemannianSmoothChristoffel


