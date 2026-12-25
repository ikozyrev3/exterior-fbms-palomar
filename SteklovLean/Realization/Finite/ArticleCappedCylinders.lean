module

public import SteklovLean.Realization.Finite.ArticleCapFaces
public import SteklovLean.Realization.Finite.ArticleMeridianPeriod

@[expose] public section

/-! Intersections of full bridges with the pieces of the capped surface. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {N X K : Type} [TopologicalSpace N] [TopologicalSpace X]
  {b : ℕ} [NeZero b] {S T D : Set N} {B P : ZMod b → Set N} {C : K → fullCylinder → N}

omit [NeZero b] in
theorem cylinder_contacts {f : N → X} (hf : IsEmbedding f)
    (cd : Pairwise fun i j => Disjoint (range (C i)) (range (C j)))
    (cb : ∀ i j, Disjoint (range (C i)) (B j))
    (cp : ∀ i j, Disjoint (range (C i)) (P j))
    (pc : ∀ i, IsPathConnected (S ∩ range (C i)) ∧ IsPathConnected (T ∩ range (C i)))
    (L : ZMod b → Set X) (cr : ∀ j, L j ∩ range f = f '' P j) :
    twoContacts (cappedBandPart (f '' S) (f '' T) (fun j => f '' B j) L)
      (fun i => range (f ∘ C i)) := by
  simp only [range_comp]
  have dis {A E : Set N} (h : Disjoint A E) : Disjoint (f '' A) (f '' E) := by
    rw [disjoint_iff_inter_eq_empty,← image_inter hf.injective,disjoint_iff_inter_eq_empty.mp h,
      image_empty]
  refine ⟨fun _ _ ne => dis (cd ne),?_⟩
  intro i
  refine ⟨.inl (.inl 0),.inl (.inl 1),?_,?_,?_⟩
  · change IsPathConnected ((f '' S) ∩ f '' range (C i))
    rw [← image_inter hf.injective]
    exact (pc i).1.image hf.continuous
  · change IsPathConnected ((f '' T) ∩ f '' range (C i))
    rw [← image_inter hf.injective]
    exact (pc i).2.image hf.continuous
  rintro ((j|j)|j) x ⟨hx,hi⟩
  · fin_cases j
    · exact .inl hx
    exact .inr hx
  · exact (disjoint_left.mp (dis (cb i j)) hi hx).elim
  have e : x ∈ L j ∩ range f := ⟨hx,image_subset_range _ _ hi⟩
  rw [cr] at e
  exact (disjoint_left.mp (dis (cp i j)) hi e).elim

omit [NeZero b] in
theorem disk_patch [CompactSpace N] [T2Space N] (A : BoundaryCircleParametrization N b D)
    (i : Fin b) : IsClosed (range (finiteCapDisk A i)) ∧ sheetPatch (range (finiteCapDisk A i)) := by
  let _ := finiteCap_hausdorff A
  have emb : IsClosedEmbedding (finiteCapDisk A i) := by
    have cont : Continuous (finiteCapDisk A i) :=
      (finiteCapDisks_continuous A).comp (continuous_const.prodMk continuous_id)
    apply cont.isClosedEmbedding
    intro x y e
    exact congrArg Prod.snd (finiteCapDisks_injective A
      (show finiteCapDisk A i x = finiteCapDisk A i y from e) (a₁ := (i,x)) (a₂ := (i,y)))
  have hp : sheetPatch BoundaryCapDisk :=
    ⟨(convex_closedBall _ _).contractibleSpace ⟨0,Metric.mem_closedBall_self zero_le_one⟩,
      (convex_closedBall _ _).locallyPathConnectedSpace⟩
  have hs := sheetPatch.homeomorph emb.isEmbedding.toHomeomorph hp
  exact ⟨emb.isClosed_range,hs⟩

theorem cylinder_piece [T2Space X] {u : fullCylinder → X} (hu : IsEmbedding u) :
    IsClosed (range u) ∧ LocallyPathConnectedSpace (range u) := by
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have cov : IsCoveringMap ((↑) : ℝ → Real.Angle) :=
    AddCircle.isCoveringMap_coe (2 * Real.pi)
  have q := cov.isOpenMap.isQuotientMap cov.continuous
    (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩)
  have hl := q.locallyPathConnectedSpace
  have ll : LocallyPathConnectedSpace ↥(Icc (0:ℝ) 1) := (convex_Icc _ _).locallyPathConnectedSpace
  exact ⟨(isCompact_range hu.continuous).isClosed,hu.toHomeomorph.locallyPathConnectedSpace⟩

def mixedPieces (S T : Set N) (B : ZMod b → Set N) (C : K → fullCylinder → N) :=
  Disjoint S T ∧ IsClosed S ∧ IsClosed T ∧
  (Pairwise fun i j => Disjoint (B i) (B j)) ∧
  (∀ i, IsClosed (B i) ∧ sheetPatch (B i)) ∧
  (∀ i, IsPathConnected (S ∩ B i) ∧ IsPathConnected (T ∩ B i)) ∧
  (Pairwise fun i j => Disjoint (range (C i)) (range (C j))) ∧
  (∀ i j, Disjoint (range (C i)) (B j)) ∧
  (∀ i, IsEmbedding (C i)) ∧
  (∀ i, IsPathConnected (S ∩ range (C i)) ∧ IsPathConnected (T ∩ range (C i))) ∧
  ∀ y, y ∈ S ∨ y ∈ T ∨ (∃ j, y ∈ B j) ∨ ∃ i, y ∈ range (C i)

set_option maxHeartbeats 1600000
theorem mixedPieces.rank_le [CompactSpace N] [T2Space N] [Finite K]
    (pieces : mixedPieces S T B C)
    (A : BoundaryCircleParametrization N b D) (ha : hasRimAtlas (fun y => y ∈ D))
    (faces : capFaces S T B P) (cp : ∀ i j, Disjoint (range (C i)) (P j))
    (σ : ZMod b ≃ Fin b) (eq : ∀ i, range (fun z => A.map (σ i,z)) = P i)
    (periods : let f := finiteCapOriginal A;
               (LocallyPathConnectedSpace ↥(f '' S) ∧
                 detectedByRims (f '' S) (fun i => range fun z => f (C i (0,z)))) ∧
               (LocallyPathConnectedSpace ↥(f '' T) ∧
                 detectedByRims (f '' T) (fun i => range fun z => f (C i (1,z))))) :
    firstRationalRank (FiniteBoundaryCap A) ≤ ↑(2 * Nat.card K) := by
  obtain ⟨st,cs,ct,bd,patch,pc,dc,cb,emb,conn,cover⟩ := pieces
  let _ := finiteCap_compact A
  let _ := finiteCap_hausdorff A
  obtain ⟨a⟩ := finiteCap_plane_atlas A ha
  let f := finiteCapOriginal A
  have hf := finiteCapOriginal_isClosedEmbedding A
  let L := fun i => range (finiteCapDisk A (σ i))
  have cd : Pairwise fun i j => Disjoint (L i) (L j) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have h : (σ j,y) = (σ i,x) := finiteCapDisks_injective A e
    exact ne (σ.injective (congrArg Prod.fst h.symm))
  have cr (i) : L i ∩ range f = f '' P i := by
    rw [← eq i]
    exact capDisk_cross_range A _
  have h := faces.lift hf.isEmbedding st bd pc L cd cr
  have contacts := cylinder_contacts hf.isEmbedding dc cb cp conn L cr
  have bands (i) := sheetPatch.image hf.isEmbedding (patch i).2
  have disks (i) := disk_patch A (σ i)
  refine bandLadder.meridian_rank_le (fun i => f ∘ C i) h contacts ?_ ?_
    (fun i => (bands i).1) (fun i => (disks i).2.1)
    (fun i => hf.isEmbedding.comp (emb i)) periods.1.2 periods.2.2
  · rintro (((i|i)|i)|i)
    · fin_cases i
      · exact ⟨hf.isClosedMap _ cs,periods.1.1⟩
      exact ⟨hf.isClosedMap _ ct,periods.2.1⟩
    · exact ⟨hf.isClosedMap _ (patch i).1,(bands i).2⟩
    · exact ⟨(disks i).1,(disks i).2.2⟩
    exact cylinder_piece (hf.isEmbedding.comp (emb i))
  intro x
  rcases finiteCap_cover A x with ⟨y,rfl⟩|⟨⟨j,z⟩,rfl⟩
  · rcases cover y with hs|ht|⟨j,hj⟩|⟨i,p,rfl⟩
    · exact ⟨.inl (.inl (.inl 0)),y,hs,rfl⟩
    · exact ⟨.inl (.inl (.inl 1)),y,ht,rfl⟩
    · exact ⟨.inl (.inl (.inr j)),y,hj,rfl⟩
    exact ⟨.inr i,p,rfl⟩
  obtain ⟨i,rfl⟩ := σ.surjective j
  exact ⟨.inl (.inr i),z,rfl⟩

end SteklovLean.Realization.Finite.BridgeScale
