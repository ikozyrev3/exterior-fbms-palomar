module

public import SteklovLean.Realization.Finite.ArticleAngleIncrement

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Independent longitudinal cycles of attached cylinders. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open CartesianCap
open scoped unitInterval
variable {X J : Type} [TopologicalSpace X] [Fintype J]

def cylinderRun (C : fullCylinder → X) (hc : Continuous C) :
    Path (C (0,0)) (C (1,0)) where
  toFun t := C (t,0)
  continuous_toFun := hc.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

def cylinderBase (C : J → fullCylinder → X) (S : Set X) :=
  IsClosed S ∧ (∀ i, IsClosedEmbedding (C i)) ∧
  (Pairwise fun i j => Disjoint (range (C i)) (range (C j))) ∧
  (∀ x, x ∈ S ∨ ∃ i, x ∈ range (C i)) ∧
  (∀ i p, C i p ∈ S ↔ p.1 = 0 ∨ p.1 = 1) ∧
  ∀ i, JoinedIn S (C i (0,0)) (C i (1,0))

variable {C : J → fullCylinder → X} {S : Set X}

theorem cylinderBase.period (h : cylinderBase C S) (j : J) :
    ∃ u : C(X,Real.Angle), (∀ x ∈ S, u x = 0) ∧
      (∀ i, i ≠ j → ∀ p, u (C i p) = 0) ∧ ∀ p, u (C j p) = turnAngle p.1 := by
  obtain ⟨cl,emb,dis,cov,hit,_⟩ := h
  let T := S ∪ ⋃ i ∈ ({j} : Set J)ᶜ, range (C i)
  have ct : IsClosed T := cl.union ((Set.toFinite _).isClosed_biUnion
    (fun i _ => (emb i).isClosed_range))
  have cover : T ∪ range (C j) = univ := by
    apply eq_univ_of_forall
    intro x
    rcases cov x with hx|⟨i,hi⟩
    · exact .inl (.inl hx)
    by_cases e : i = j
    · exact .inr (e ▸ hi)
    exact .inl (.inr (mem_iUnion₂.mpr ⟨i,e,hi⟩))
  have edge (p) (hp : C j p ∈ T) : p.1 = 0 ∨ p.1 = 1 := by
    rcases hp with hs|hs
    · exact (hit _ _).mp hs
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hs
    exact (disjoint_left.mp (dis (show i ≠ j from hi)) hp (mem_range_self _)).elim
  obtain ⟨u,zero,turn⟩ := cylinder_angle (emb j) ct cover edge
  exact ⟨u,fun x hx => zero x (.inl hx),
    fun i hi p => zero _ (.inr (mem_iUnion₂.mpr ⟨i,hi,mem_range_self _⟩)),turn⟩


end SteklovLean.Realization.Finite.BridgeScale
