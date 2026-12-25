module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.SmoothRiemannianMetricPullback
end SteklovLean.SmoothRiemannianMetricPullback

@[expose] public section

/-! Local original metric tensors in the installed transferred charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.TransferredOriginalMetric
open SmoothRiemannianMetricPullback
abbrev Plane := ℝ × ℝ
variable {E H X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Z]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
  [ChartedSpace Plane Z] [IsManifold 𝓘(ℝ,Plane) ∞ Z]
  (j : X → Z) (a : OpenPartialHomeomorph X Plane) (A : OpenPartialHomeomorph Z Plane)
  (hAs : A.source = j '' a.source) (hAt : A.target = a.target)
  (hAr : ∀ x ∈ a.source, A (j x) = a x)

/-- Retained source chart witnesses in a specified installed atlas. -/
def ChartDataAt (z : Z) : Prop :=
  ∃ a : OpenPartialHomeomorph X Plane, ∃ A : OpenPartialHomeomorph Z Plane,
    z ∈ A.source ∧ A ∈ atlas Plane Z ∧
    A.source = j '' a.source ∧ A.target = a.target ∧
    (∀ x ∈ a.source, A (j x) = a x) ∧
    ContMDiffOn I 𝓘(ℝ,Plane) ∞ a a.source ∧
    ContMDiffOn 𝓘(ℝ,Plane) I ∞ a.symm a.target


variable (hA : A ∈ atlas Plane Z)
  (ha : ContMDiffOn I 𝓘(ℝ,Plane) ∞ a a.source)
  (hai : ContMDiffOn 𝓘(ℝ,Plane) I ∞ a.symm a.target)


variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _))


end SteklovLean.TransferredOriginalMetric


