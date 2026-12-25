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
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.VectorBundle.Riemannian

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePhysicalBoundaryCaps
end SteklovLean.FinitePhysicalBoundaryCaps
namespace SteklovLean.PhysicalBoundaryCapPushout
end SteklovLean.PhysicalBoundaryCapPushout
namespace SteklovLean.PhysicalBoundaryComponents
end SteklovLean.PhysicalBoundaryComponents
namespace SteklovLean.PhysicalCapRimCircle
end SteklovLean.PhysicalCapRimCircle

@[expose] public section

/-! # Assemble selected component circles without making new circle choices -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.SelectedBoundaryCircleRims
open PhysicalBoundaryComponents PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open PhysicalCapRimCircle
variable {B : Type*} [TopologicalSpace B]

def representative (c : ConnectedComponents B) : B :=
  (ConnectedComponents.surjective_coe c).choose


variable [LocallyPathConnectedSpace B] {L : ℕ}
  (index : ConnectedComponents B ≃ Fin L) (T : ConnectedComponents B → ℝ)
  (hT : ∀ c, 0 < T c)
  (H : ∀ c, AddCircle (T c) ≃ₜ connectedComponent (representative c))
  (R : Fin L → ℝ) (hR : ∀ l, 0 < R l)


end SteklovLean.SelectedBoundaryCircleRims


