module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.Realization.Finite.CapPathCover

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set CategoryTheory CategoryTheory.Limits Convexity Metric
open scoped Simplicial unitInterval
namespace SteklovLean.Realization.Finite.CartesianCap

variable {X : Type*} [TopologicalSpace X] {G : Type*} [AddCommGroup G]

theorem patch_primitive (F : ∀ {x y : X}, Path x y → G)
    (add : ∀ {x y z : X} (p : Path x y) (q : Path y z), F (p.trans q) = F p + F q)
    (hom : ∀ {x y : X} (p q : Path x y), p.Homotopic q → F p = F q)
    (U : Set X) (cu : ContractibleSpace U) (o : X) (ho : o ∈ U) :
    ∃ f : X → G, (∀ x (p : Path o x), (∀ t, p t ∈ U) → f x = F p) ∧
      ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ U) → F p = f y - f x := by
  classical
  have pc := isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace U)
  have h (x : X) (hx : x ∈ U) := pc.joinedIn o ho x hx
  let f (x : X) := if hx : x ∈ U then F (h x hx).somePath else 0
  have eq (x : X) (p : Path o x) (hp : ∀ t, p t ∈ U) : f x = F p := by
    have hx : x ∈ U := p.target ▸ hp 1
    simp only [f,dite_eq_left hx]
    exact hom _ _ (homotopic_in_patch cu _ _ (h x hx).somePath_mem hp)
  refine ⟨f,eq,?_⟩
  intro x y p hp
  have hx : x ∈ U := p.source ▸ hp 0
  let q := (h x hx).somePath
  have mem : ∀ t, (q.trans p) t ∈ U := by
    intro t
    have m := mem_range_self (f := ((q.trans p) : I → X)) t
    rw [Path.trans_range] at m
    rcases m with (⟨s,e⟩|⟨s,e⟩) <;> rw [← e]
    · exact (h x hx).somePath_mem s
    · exact hp s
  rw [eq y _ mem,eq x q (h x hx).somePath_mem,add]
  abel


universe u


open Manifold Bundle
open scoped Manifold ContDiff
open FraserSargentProperEmbedding (HalfCylinder)


end SteklovLean.Realization.Finite.CartesianCap


