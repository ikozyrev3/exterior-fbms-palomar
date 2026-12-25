module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.FraserSargentProperEmbedding

@[expose] public section

/-! Path connectivity of retained sheets under finitely many disk and
half-disk cuts. The seam can be a circle or a closed arc. -/
noncomputable section
open Set Topology
open scoped unitInterval
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {X : Type} [TopologicalSpace X] {S D : Set X}

/-- A path can be stopped at its first encounter with a closed cap.
Only relative closedness along the path matters. -/
theorem path_to_cut {x y : X} (hx : x ∈ S) (hy : y ∈ D)
    (hS : IsClosed S) (hD : IsClosed D) (h : JoinedIn (S ∪ D) x y) :
    ∃ z ∈ S ∩ D, JoinedIn S x z := by
  obtain ⟨p,hp⟩ := h
  have hn : (p ⁻¹' D).Nonempty := ⟨1,by simpa using hy⟩
  obtain ⟨t,ht⟩ := (hD.preimage p.continuous).isCompact.exists_isLeast hn
  have hsub : Icc (0:I) t ⊆ p ⁻¹' S ∪ p ⁻¹' D := fun u _ => hp u
  have h0 : (0:I) ≤ t := bot_le
  obtain ⟨u,hu,huS,huD⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (hS.preimage p.continuous) (hD.preimage p.continuous) hsub
    ⟨0,⟨le_rfl,h0⟩,by simpa using hx⟩ ⟨t,⟨h0,le_rfl⟩,ht.1⟩
  have E := le_antisymm hu.2 (ht.2 huD)
  subst u
  refine ⟨p t,⟨huS,ht.1⟩,?_⟩
  have h' : JoinedIn S (p 0) (p t) := by
    refine ⟨p.subpath 0 t,fun v => ?_⟩
    have m := mem_range_self (f := (p.subpath 0 t : I → X)) v
    rw [Path.range_subpath_of_le _ _ _ h0] at m
    obtain ⟨w,hw,e⟩ := m
    rw [← e]
    rcases hp w with m | m
    · exact m
    · rw [le_antisymm hw.2 (ht.2 m)]
      exact huS
  simpa using h'

theorem pathConnected_after_cut (hS : IsClosed S) (hD : IsClosed D)
    (h : IsPathConnected (S ∪ D)) (he : IsPathConnected (S ∩ D)) :
    IsPathConnected S := by
  obtain ⟨y,hy⟩ := he.nonempty
  refine ⟨y,hy.1,?_⟩
  intro x hx
  obtain ⟨z,hz,hxz⟩ := path_to_cut hx hy.2 hS hD
    (h.joinedIn x (.inl hx) y (.inr hy.2))
  exact ((he.joinedIn y hy z hz).mono inter_subset_left).trans hxz.symm

theorem pathConnected_after_finite_cuts {J : Type} [Finite J]
    (D : J → Set X) (hS : IsClosed S) (hD : ∀ i, IsClosed (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (h : IsPathConnected (S ∪ ⋃ i, D i))
    (he : ∀ i, IsPathConnected (S ∩ D i)) : IsPathConnected S := by
  classical
  let M := fun t : Set J => S ∪ ⋃ i ∈ t, D i
  have H (t : Set J) (ht : t.Finite) : IsPathConnected (M t) → IsPathConnected S := by
    induction t,ht using Set.Finite.induction_on with
    | empty => simp [M]
    | @insert i t hi ht ih =>
      intro h'
      apply ih
      have hcl : IsClosed (M t) := hS.union (ht.isClosed_biUnion (fun j _ => hD j))
      have e : M (insert i t) = M t ∪ D i := by
        simp only [M,biUnion_insert]
        rw [union_comm (D i),union_assoc]
      rw [e] at h'
      refine pathConnected_after_cut hcl (hD i) h' ?_
      have hu : Disjoint (⋃ j ∈ t, D j) (D i) := by
        apply disjoint_iUnion_left.mpr
        intro j
        apply disjoint_iUnion_left.mpr
        intro hj
        exact hd (show j ≠ i from fun e => hi (e ▸ hj))
      unfold M
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hu,union_empty]
      exact he i
  exact H univ (finite_univ) (by simpa [M] using h)


open FraserSargentProperEmbedding (HalfCylinder)


end SteklovLean.Realization.Finite.BridgeScale
