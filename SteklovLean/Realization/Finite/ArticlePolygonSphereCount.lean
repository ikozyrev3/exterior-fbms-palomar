module

public import SteklovLean.Realization.Finite.ArticleCollarQuotient
public import SteklovLean.Realization.Finite.ArticlePolygonLoops
public import SteklovLean.Realization.Finite.ArticlePolygonSectorDistance

@[expose] public section

/-! Counting the sphere slice of the complete genus-zero assembly. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds
variable {b : ℕ} [NeZero b] {τ d r : ℝ}


def loopSides (F : ZMod b → RectMap) (j : ZMod b) :=
  range (rectangleSide (F j) true) ∪ range (rectangleSide (F (j+1)) false)

omit [NeZero b] in
theorem loopSides_disjoint {F : ZMod b → RectMap}
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F)) :
    Pairwise fun j k => Disjoint (loopSides F j) (loopSides F k) := by
  have eq {j k : ZMod b} {a z : Bool} {X : ExteriorAmbient}
      (hm : X ∈ range (rectangleSide (F j) a)) (hn : X ∈ range (rectangleSide (F k) z)) :
      j = k ∧ a = z := by
    obtain ⟨u,rfl⟩ := hm
    obtain ⟨v,e⟩ := hn
    have h : (v,(⟨k,sideAngle z⟩ : Σ _ : ZMod b, ↥coreAngles)) =
        (u,(⟨j,sideAngle a⟩ : Σ _ : ZMod b, ↥coreAngles)) := he.injective e
    refine ⟨congrArg (fun p => p.2.1) h.symm,?_⟩
    have h' : (sideAngle z).val = (sideAngle a).val := congrArg (fun p => p.2.2.val) h
    cases a <;> cases z <;> simp [sideAngle,edgeAngle] at h' ⊢ <;> linarith [Real.pi_pos]
  intro j k hjk
  apply disjoint_left.mpr
  rintro X (hj|hj) (hk|hk)
  · exact hjk (eq hj hk).1
  · exact Bool.noConfusion (eq hj hk).2
  · exact Bool.noConfusion (eq hj hk).2
  · exact hjk (add_right_cancel (eq hj hk).1)

theorem loopSides_contact {h : collarAtlas (genusZeroNativeData b d) τ d r}
    {R S : ZMod b → Set ExteriorAmbient} (hR : rimChain h 0 R) (hS : rimChain h 1 S)
    {F : ZMod b → RectMap}
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F))
    (ha : ∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j)
    (ht : 0 < τ) (hs : separateShells (genusZeroNativeData b d) τ)
    (att : realizesAttachment (retainedSheets (genusZeroNativeData b d) τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F)) (j : ZMod b) :
    loopSides F j ∩ retainedSheets (genusZeroNativeData b d) τ d ⊆ R j ∪ S j := by
  let G := bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F
  have e := attachment_inter
    (fun p => (congrFun (ha p.1).1 p.2).symm ▸ h.arc_retained ht hs p.1 0 p.2)
    (fun p => (congrFun (ha p.1).2 p.2).symm ▸ h.arc_retained ht hs p.1 1 p.2) att
  have step (k : ZMod b) (a : Bool) (hl : h.arc 0 k (sideAngle a) ∈ R j)
      (hr : h.arc 1 k (sideAngle a) ∈ S j) {X : ExteriorAmbient}
      (hm : X ∈ range (rectangleSide (F k) a))
      (hx : X ∈ retainedSheets (genusZeroNativeData b d) τ d) : X ∈ R j ∪ S j := by
    obtain ⟨u,rfl⟩ := hm
    let p : Σ _ : ZMod b, ↥coreAngles := ⟨k,sideAngle a⟩
    have hX : G (u,p) ∈ range (endEdge G) ∪ range (startEdge G) :=
      e ▸ (show G (u,p) ∈ range G ∩ retainedSheets (genusZeroNativeData b d) τ d from
        ⟨mem_range_self _,hx⟩)
    rcases hX with ⟨q,hq⟩|⟨q,hq⟩
    · have eq : (⟨1,by simp⟩,q) = (u,p) := he.injective hq
      have hu := (congrArg Prod.fst eq).symm
      dsimp only at hu
      rw [hu]
      exact Or.inr ((congrFun (ha k).2 (sideAngle a)).symm ▸ hr : endEdge (F k) (sideAngle a) ∈ S j)
    · have eq : (⟨0,by simp⟩,q) = (u,p) := he.injective hq
      have hu := (congrArg Prod.fst eq).symm
      dsimp only at hu
      rw [hu]
      exact Or.inl ((congrFun (ha k).1 (sideAngle a)).symm ▸ hl : startEdge (F k) (sideAngle a) ∈ R j)
  rintro X ⟨hx|hx,hm⟩
  · exact step j true (hR.2.1 j).2.2.1 (hS.2.1 j).2.2.1 hx hm
  · exact step (j+1) false (hR.2.1 j).2.2.2 (hS.2.1 j).2.2.2 hx hm

theorem polygonLoop_disjoint {h : collarAtlas (genusZeroNativeData b d) τ d r}
    {R S : ZMod b → Set ExteriorAmbient} (hR : rimChain h 0 R) (hS : rimChain h 1 S)
    (hr : ∀ j, R j ⊆ gapSector b d j) (hs : ∀ j, S j ⊆ gapSector b d j)
    (hd : 0 < d) (hd1 : d < 1/2) {F : ZMod b → RectMap}
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F))
    (hx : ∀ j, loopSides F j ∩ retainedSheets (genusZeroNativeData b d) τ d ⊆ R j ∪ S j) :
    Pairwise fun j k => Disjoint (polygonLoop F R S j) (polygonLoop F R S k) := by
  have sub {i : Fin 2} {P} (hp : rimChain h i P) (j) :
      P j ⊆ retainedSheets (genusZeroNativeData b d) τ d := by
    intro X hX
    have hm : X ∈ ⋃ k, P k := mem_iUnion.mpr ⟨j,hX⟩
    rw [← hp.1] at hm
    obtain ⟨θ,hθ,rfl⟩ := hm
    exact mem_iUnion.mpr ⟨i,_,hθ,rfl⟩
  have split (j) : polygonLoop F R S j = (R j ∪ S j) ∪ loopSides F j := by
    unfold polygonLoop loopSides
    rw [union_assoc]
    exact union_union_union_comm _ _ _ _
  have sec (j) : R j ∪ S j ⊆ gapSector b d j := union_subset (hr j) (hs j)
  have ret (j) := union_subset (sub hR j) (sub hS j)
  intro j k hjk
  rw [split,split]
  have sep := disjoint_left.mp (gapSector_disjoint b hd hd1 hjk)
  apply disjoint_left.mpr
  rintro X (hj|hj) (hk|hk)
  · exact sep (sec j hj) (sec k hk)
  · exact sep (sec j hj) (sec k (hx k ⟨hk,ret j hj⟩))
  · exact sep (sec j (hx j ⟨hj,ret k hk⟩)) (sec k hk)
  · exact disjoint_left.mp (loopSides_disjoint he hjk) hj hk


end SteklovLean.Realization.Finite.BridgeScale
