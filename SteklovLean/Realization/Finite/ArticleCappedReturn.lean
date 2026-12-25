module

public import SteklovLean.Realization.Finite.ArticleCappedCylinders
public import SteklovLean.Realization.Finite.ArticleLongitudinalCycles

@[expose] public section

/-! Return paths through a half bridge, avoiding the full bridge interiors. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {N J : Type} [TopologicalSpace N] [T2Space N] [Fintype J] {b : ℕ} [NeZero b]
    {C : J → fullCylinder → N} {B : ZMod b → Set N} {S T D : Set N}

omit [T2Space N] [Fintype J] [NeZero b] in
theorem mixedPieces.return_path (h : mixedPieces S T B C)
    (s : IsPathConnected S) (t : IsPathConnected T) :
    ∀ x ∈ S, ∀ y ∈ T, JoinedIn (S ∪ T ∪ ⋃ j, B j) x y := by
  intro x hx y hy
  obtain ⟨_,_,_,_,patch,pc,_⟩ := h
  obtain ⟨p,hp,hp'⟩ := (pc 0).1.nonempty
  obtain ⟨q,hq,hq'⟩ := (pc 0).2.nonempty
  have cp := (patch 0).2.1
  have path : IsPathConnected (B 0) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  refine ((s.joinedIn x hx p hp).mono (fun _ a => .inl (.inl a))).trans ?_
  exact ((path.joinedIn p hp' q hq').mono
    (fun _ a => .inr (mem_iUnion.mpr ⟨0,a⟩))).trans
      ((t.joinedIn q hq y hy).mono (fun _ a => .inl (.inr a)))

omit [Fintype J] in
theorem mixedPieces.capped_base [CompactSpace N] (h : mixedPieces S T B C)
    (A : BoundaryCircleParametrization N b D)
    (miss : ∀ i p, C i p ∉ D)
    (edge : ∀ i p, (C i p ∈ S ↔ p.1 = 0) ∧ (C i p ∈ T ↔ p.1 = 1))
    (join : ∀ i, JoinedIn (S ∪ T ∪ ⋃ j, B j) (C i (0,0)) (C i (1,0))) :
    ∃ W, cylinderBase (fun i => finiteCapOriginal A ∘ C i) W := by
  obtain ⟨_,cs,ct,_,patch,_,dis,cb,emb,_,cover⟩ := h
  let _ := finiteCap_hausdorff A
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  let f := finiteCapOriginal A
  have hf := finiteCapOriginal_isClosedEmbedding A
  let L := S ∪ T ∪ ⋃ j, B j
  let E := fun p : Fin b × BoundaryCapDisk => finiteCapDisk A p.1 p.2
  let W := f '' L ∪ range E
  refine ⟨W,(hf.isClosedMap _ ((cs.union ct).union
    (isClosed_iUnion_of_finite (fun j => (patch j).1)))).union
    (finiteCapDisks_isClosedEmbedding A).isClosed_range,?_,?_,?_,?_,?_⟩
  · exact fun i => hf.comp ((emb i).continuous.isClosedEmbedding (emb i).injective)
  · intro i j ne
    rw [range_comp,range_comp,disjoint_iff_inter_eq_empty,← image_inter hf.injective,
      disjoint_iff_inter_eq_empty.mp (dis ne),image_empty]
  · intro x
    rcases finiteCap_cover A x with ⟨y,rfl⟩|⟨p,rfl⟩
    · rcases cover y with a|a|⟨j,a⟩|⟨i,p,rfl⟩
      · exact .inl (.inl ⟨y,.inl (.inl a),rfl⟩)
      · exact .inl (.inl ⟨y,.inl (.inr a),rfl⟩)
      · exact .inl (.inl ⟨y,.inr (mem_iUnion.mpr ⟨j,a⟩),rfl⟩)
      exact .inr ⟨i,p,rfl⟩
    exact .inl (.inr ⟨p,rfl⟩)
  · intro i p
    constructor
    · rintro (⟨x,hx,e⟩|⟨⟨j,z⟩,e⟩)
      · have eq : x = C i p := hf.injective e
        subst x
        rcases hx with (a|a)|a
        · exact .inl ((edge _ _).1.mp a)
        · exact .inr ((edge _ _).2.mp a)
        obtain ⟨j,hj⟩ := mem_iUnion.mp a
        exact (disjoint_left.mp (cb i j) (mem_range_self _) hj).elim
      obtain ⟨θ,he,_⟩ := (finiteCap_cross_iff A (C i p) j z).mp e.symm
      exact (miss i p (A.range_eq.subset ⟨(j,θ),he⟩)).elim
    intro e
    exact .inl ⟨C i p,.inl (e.imp (edge i p).1.mpr (edge i p).2.mpr),rfl⟩
  intro i
  exact ((join i).map hf.continuous.continuousOn).mono subset_union_left

end SteklovLean.Realization.Finite.BridgeScale
