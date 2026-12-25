module

public import SteklovLean.Realization.Finite.ArticleBandPrimitive
public import SteklovLean.Realization.Finite.ArticleCapPlane
public import SteklovLean.Realization.Finite.ArticleFilledSheetCuts
public import SteklovLean.Realization.Finite.FiniteCappingSeparation

@[expose] public section

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {b : ℕ} [NeZero b] {D : Set N}

def capFaces (S T : Set N) (B P : ZMod b → Set N) :=
  ∀ i, ∃ R Q U W : Set N,
    IsPathConnected R ∧ IsPathConnected Q ∧ IsPathConnected U ∧ IsPathConnected W ∧
    R ⊆ S ∧ Q ⊆ T ∧ U ⊆ B i ∧ W ⊆ B (i+1) ∧
    (R ∩ U).Nonempty ∧ (Q ∩ U).Nonempty ∧ (R ∩ W).Nonempty ∧ (Q ∩ W).Nonempty ∧
    P i = R ∪ Q ∪ U ∪ W

omit [NeZero b] in
theorem capFaces.lift {S T : Set N} {B P : ZMod b → Set N}
    (faces : capFaces S T B P) {f : N → X} (hf : IsEmbedding f)
    (st : Disjoint S T) (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (pc : ∀ i, IsPathConnected (S ∩ B i) ∧ IsPathConnected (T ∩ B i))
    (C : ZMod b → Set X) (cd : Pairwise fun i j => Disjoint (C i) (C j))
    (cross : ∀ i, C i ∩ range f = f '' P i) :
    bandLadder (f '' S) (f '' T) (fun i => f '' B i) C := by
  have dis {U V : Set N} (h : Disjoint U V) : Disjoint (f '' U) (f '' V) := by
    rw [disjoint_iff_inter_eq_empty,← image_inter hf.injective,disjoint_iff_inter_eq_empty.mp h,
      image_empty]
  refine ⟨dis st,fun _ _ ne => dis (bd ne),cd,?_,?_⟩
  · intro i
    rw [← image_inter hf.injective,← image_inter hf.injective]
    exact ⟨(pc i).1.image hf.continuous,(pc i).2.image hf.continuous⟩
  intro i
  obtain ⟨R,Q,U,W,r,q,u,w,sr,sq,su,sw,ru,qu,rw',qw,eq⟩ := faces i
  have e : C i ∩ range f = f '' R ∪ f '' Q ∪ f '' U ∪ f '' W := by
    rw [cross,eq,image_union,image_union,image_union]
  have sub : f '' R ∪ f '' Q ∪ f '' U ∪ f '' W ⊆ C i := e ▸ inter_subset_left
  refine ⟨f '' R,f '' Q,f '' U,f '' W,r.image hf.continuous,q.image hf.continuous,
    u.image hf.continuous,w.image hf.continuous,
    subset_inter (image_mono sr) (fun _ h => sub (.inl (.inl (.inl h)))),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact subset_inter (image_mono sq) (fun _ h => sub (.inl (.inl (.inr h))))
  · exact subset_inter (image_mono su) (fun _ h => sub (.inl (.inr h)))
  · exact subset_inter (image_mono sw) (fun _ h => sub (.inr h))
  · rw [← image_inter hf.injective]; exact ru.image f
  · rw [← image_inter hf.injective]; exact qu.image f
  · rw [← image_inter hf.injective]; exact rw'.image f
  · rw [← image_inter hf.injective]; exact qw.image f
  rw [← e]
  exact inter_subset_inter_right _ (union_subset (union_subset (image_subset_range _ _)
    (image_subset_range _ _)) (iUnion_subset fun _ => image_subset_range _ _))

omit [NeZero b] in
theorem capDisk_cross_range (A : BoundaryCircleParametrization N b D) (i : Fin b) :
    range (finiteCapDisk A i) ∩ range (finiteCapOriginal A) =
      finiteCapOriginal A '' range (fun z => A.map (i,z)) := by
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,y,hy⟩
    obtain ⟨θ,e,_⟩ := (finiteCap_cross_iff A y i z).mp hy
    exact ⟨y,⟨θ,e⟩,hy⟩
  rintro ⟨_,⟨θ,rfl⟩,rfl⟩
  exact ⟨⟨capDiskBoundary θ,((finiteCap_cross_iff A _ _ _).mpr ⟨θ,rfl,rfl⟩).symm⟩,mem_range_self _⟩

theorem sheetPatch.image {f : X → N} (hf : IsEmbedding f) {S : Set X} (h : sheetPatch S) :
    sheetPatch ↥(f '' S) := by
  have eq : range (f ∘ (Subtype.val : S → X)) = f '' S := by rw [range_comp,Subtype.range_val]
  exact sheetPatch.homeomorph ((hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr eq)) h

theorem capped_faces_rank [CompactSpace N] [T2Space N] (A : BoundaryCircleParametrization N b D)
    (ha : hasRimAtlas (fun y => y ∈ D)) {S T : Set N} {B P : ZMod b → Set N}
    (faces : capFaces S T B P) (st : Disjoint S T)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (pc : ∀ i, IsPathConnected (S ∩ B i) ∧ IsPathConnected (T ∩ B i))
    (cover : S ∪ T ∪ ⋃ i, B i = univ)
    (pieces : ∀ i, IsClosed (bandPart S T B i) ∧ sheetPatch (bandPart S T B i))
    (σ : ZMod b ≃ Fin b) (eq : ∀ i, range (fun z => A.map (σ i,z)) = P i) :
    firstRationalRank (FiniteBoundaryCap A) = 0 := by
  let _ := finiteCap_compact A
  let _ := finiteCap_hausdorff A
  obtain ⟨a⟩ := finiteCap_plane_atlas A ha
  let f := finiteCapOriginal A
  have hf := finiteCapOriginal_isClosedEmbedding A
  let C := fun i => range (finiteCapDisk A (σ i))
  have cd : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have h : (σ j,y) = (σ i,x) := finiteCapDisks_injective A e
    exact ne (σ.injective (congrArg Prod.fst h.symm))
  have cr (i) : C i ∩ range f = f '' P i := by
    rw [← eq i]
    exact capDisk_cross_range A _
  have h := faces.lift hf.isEmbedding st bd pc C cd cr
  apply band_rank_zero (TopCat.of (FiniteBoundaryCap A)) h
  · rintro (i|i)
    · have hp := pieces i
      have hc := hf.isClosedMap _ hp.1
      have hs := sheetPatch.image hf.isEmbedding hp.2
      rcases i with i|i
      · fin_cases i <;> exact ⟨hc,hs.2,hs.1⟩
      exact ⟨hc,hs.2,hs.1⟩
    have emb : IsClosedEmbedding (finiteCapDisk A (σ i)) := by
      have cont : Continuous (finiteCapDisk A (σ i)) :=
        (finiteCapDisks_continuous A).comp (continuous_const.prodMk continuous_id)
      apply cont.isClosedEmbedding
      intro x y e
      exact congrArg Prod.snd (finiteCapDisks_injective A
        (show finiteCapDisk A (σ i) x = finiteCapDisk A (σ i) y from e) (a₁ := (σ i,x)) (a₂ := (σ i,y)))
    have hp : sheetPatch BoundaryCapDisk :=
      ⟨(convex_closedBall _ _).contractibleSpace ⟨0,Metric.mem_closedBall_self zero_le_one⟩,
        (convex_closedBall _ _).locallyPathConnectedSpace⟩
    have hs := sheetPatch.homeomorph emb.isEmbedding.toHomeomorph hp
    exact ⟨emb.isClosed_range,hs.2,hs.1⟩
  intro x
  rcases finiteCap_cover A x with ⟨y,rfl⟩|⟨⟨j,z⟩,rfl⟩
  · have hy : y ∈ S ∪ T ∪ ⋃ i, B i := cover.symm ▸ mem_univ y
    rcases hy with (hs|ht)|hb
    · exact ⟨.inl (.inl 0),y,hs,rfl⟩
    · exact ⟨.inl (.inl 1),y,ht,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact ⟨.inl (.inr i),y,hi,rfl⟩
  obtain ⟨i,rfl⟩ := σ.surjective j
  exact ⟨.inr i,z,rfl⟩

end SteklovLean.Realization.Finite.BridgeScale
