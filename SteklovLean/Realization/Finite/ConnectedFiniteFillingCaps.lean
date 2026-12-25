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
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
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
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.FinitePunctureTopology

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePhysicalBoundaryCaps
end SteklovLean.FinitePhysicalBoundaryCaps
namespace SteklovLean.PhysicalBoundaryCapHausdorff
end SteklovLean.PhysicalBoundaryCapHausdorff
namespace SteklovLean.PhysicalBoundaryCapPushout
end SteklovLean.PhysicalBoundaryCapPushout
namespace SteklovLean.RegularEndGraph
end SteklovLean.RegularEndGraph

@[expose] public section

/-! Connectedness of the actual puncture filling and finite disk attachment.
Every genuine added disk meets the connected original piece. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Topology
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- A connected base and connected pieces meeting that base give a connected
whole space when their actual images cover it. Empty index families are allowed. -/
theorem connectedSpace_of_star_cover {Z J : Type*} [TopologicalSpace Z]
    (s : Set Z) (t : J → Set Z) (hs : IsConnected s)
    (ht : ∀ j, IsConnected (t j)) (hmeet : ∀ j, (s ∩ t j).Nonempty)
    (hcover : s ∪ ⋃ j, t j = univ) : ConnectedSpace Z := by
  apply connectedSpace_iff_univ.mpr
  rw [← hcover]
  obtain ⟨x,hx⟩ := hs.nonempty
  refine ⟨⟨x,Or.inl hx⟩,?_⟩
  apply isPreconnected_of_forall x
  intro y hy
  rcases hy with hy | hy
  · exact ⟨s,subset_union_left,hx,hy,hs.isPreconnected⟩
  · obtain ⟨j,hjy⟩ := mem_iUnion.mp hy
    refine ⟨s ∪ t j,union_subset subset_union_left ?_,Or.inl hx,Or.inr hjy,
      (hs.union (hmeet j) (ht j)).isPreconnected⟩
    exact (subset_iUnion t j).trans subset_union_right

open FinitePunctureValueGluing FinitePunctureTopology

/-- Actual filling is connected whenever the original carrier is connected.
Only positive full-disk radii are needed; end-chart hypotheses are unnecessary. -/
theorem filling_connectedSpace {M J : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (hR : ∀ j, 0 < R j) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ConnectedSpace (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply connectedSpace_of_star_cover (range (ofOriginal : M → Filling (M := M) (J := J)))
    (fun j ↦ range (filledDiskMap p R j))
    (isConnected_range (continuous_ofOriginal p R hR))
  · intro j
    letI : ConnectedSpace (Disk R j) := isConnected_iff_connectedSpace.mp (Metric.isConnected_ball (hR j))
    exact isConnected_range (continuous_filledChartInverse p R hR j)
  · intro j
    let z : ℂ := (R j / 2 : ℝ)
    have hz : z ≠ 0 := by
      dsimp only [z]
      exact_mod_cast (ne_of_gt (half_pos (hR j)))
    have hzmem : z ∈ Metric.ball (0 : ℂ) (R j) := by
      rw [Metric.mem_ball,dist_zero_right]
      dsimp [z]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos (hR j))]
      linarith [hR j]
    refine ⟨ofOriginal ((p j).symm z),⟨_,rfl⟩,⟨z,hzmem⟩,?_⟩
    exact filledChartInverse_of_ne p j hz
  · ext q
    constructor
    · intro _; exact mem_univ _
    · intro _
      cases q with
      | inl x => exact Or.inl ⟨x,rfl⟩
      | inr j =>
          right
          refine mem_iUnion.mpr ⟨j,⟨0,by simpa only [Metric.mem_ball,dist_self] using hR j⟩,?_⟩
          exact filledChartInverse_zero p j

open PhysicalBoundaryCapPushout PhysicalBoundaryCapHausdorff FinitePhysicalBoundaryCaps RegularEndGraph
universe u


end SteklovLean.Realization.Finite


