module

public import SteklovLean.Realization.Finite.ArticleMixedPieces

@[expose] public section

/-! Boundary parametrizations respecting the cyclic order of the half bridges. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open ForceBallField
variable {U : Type} [Fintype U] {b : ℕ} [NeZero b] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U (ZMod b)} {a : collarAtlas A τ d r}
variable {G : U → fullCylinder → ExteriorAmbient} {F : ZMod b → RectMap}
variable {N : Type} [TopologicalSpace N] {R S : ZMod b → Set ExteriorAmbient}

theorem mixedAttachment.faces (hm : mixedAttachment A τ d G F)
    (hR : mixedChain a 0 R) (hS : mixedChain a 1 S)
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    {k : ↥(mixedSurface A τ d G F) → N} (hk : IsEmbedding k) :
    let L := fun i => closure (range (k ∘ sheetInUnion A τ d (⋃ l, range (mixedBridge G F l)) i))
    let B := fun j => range (k ∘ patchInMixed A τ d G F (.inr j))
    capFaces (L 0) (L 1) B (fun j => toFilling k (polygonLoop F R S j)) := by
  intro L B
  let M := mixedSurface A τ d G F
  have he := hm.halfEmbedding
  have rim {i : Fin 2} {P} (h : mixedChain a i P) (j) :
      P j ⊆ M ∧ toFilling k (P j) ⊆ L i := by
    have sub : P j ⊆ rimMap A τ d i '' parameterRim A τ d i :=
      (subset_iUnion P j).trans h.1.symm.subset
    constructor
    · intro X hx
      obtain ⟨θ,hθ,rfl⟩ := sub hx
      exact .inl (mem_iUnion.mpr ⟨i,_,hθ,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨θ,hθ,eq⟩ := sub hx
    exact subset_closure ⟨⟨_,hθ⟩,congrArg k (Subtype.ext eq)⟩
  let W (j) (s : Bool) := range (rectangleSide (F j) s)
  have side (j s) : W j s ⊆ M ∧ toFilling k (W j s) ⊆ B j ∧ IsPathConnected (W j s) := by
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      exact .inr (mem_iUnion.mpr ⟨.inr j,(t,sideAngle s),rfl⟩)
    · rintro _ ⟨x,⟨t,e⟩,rfl⟩
      exact ⟨(t,sideAngle s),congrArg k (Subtype.ext e)⟩
    let _ : PathConnectedSpace (Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc _ _).isPathConnected ⟨0,by simp⟩)
    exact isPathConnected_range (show Continuous (rectangleSide (F j) s) from
      he.continuous.comp (continuous_id.prodMk (continuous_const (y :=
        (⟨j,sideAngle s⟩ : Σ _ : ZMod b, ↥coreAngles)))))
  have meet {P Q : Set ExteriorAmbient} (m : Q ⊆ M) {x} (p : x ∈ P) (q : x ∈ Q) :
      (toFilling k P ∩ toFilling k Q).Nonempty :=
    ⟨k ⟨x,m q⟩,⟨⟨x,m q⟩,p,rfl⟩,⟨x,m q⟩,q,rfl⟩
  intro j
  have u := side j true
  have w := side (j+1) false
  refine ⟨toFilling k (R j),toFilling k (S j),toFilling k (W j true),
    toFilling k (W (j+1) false),toFilling_path hk (rim hR j).1 (hR.2.1 j).2.1,
    toFilling_path hk (rim hS j).1 (hS.2.1 j).2.1,toFilling_path hk u.1 u.2.2,
    toFilling_path hk w.1 w.2.2,(rim hR j).2,(rim hS j).2,u.2.1,w.2.1,
    meet u.1 (hR.2.1 j).2.2.1 ⟨0,congrFun (ha j).1 _⟩,
    meet u.1 (hS.2.1 j).2.2.1 ⟨1,congrFun (ha j).2 _⟩,
    meet w.1 (hR.2.1 j).2.2.2 ⟨0,congrFun (ha (j+1)).1 _⟩,
    meet w.1 (hS.2.1 j).2.2.2 ⟨1,congrFun (ha (j+1)).2 _⟩,?_⟩
  simp only [toFilling,polygonLoop,W,preimage_union,image_union]
  ac_rfl

theorem mixedAttachment.face_parametrization (hm : mixedAttachment A τ d G F)
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hv : IsClosedEmbedding (verticalFamily A τ d)) (hr : ∀ i, shiftedRim a i)
    (hx : mixedExterior A τ d G F)
    {k : ↥(mixedSurface A τ d G F) → N} (hk : IsEmbedding k) :
    let L := fun i => closure (range (k ∘ sheetInUnion A τ d (⋃ l, range (mixedBridge G F l)) i))
    let B := fun j => range (k ∘ patchInMixed A τ d G F (.inr j))
    ∃ Q : BoundaryCircleParametrization N b (k '' {x | ‖x.val‖ = 1}),
      ∃ σ : ZMod b ≃ Fin b, let P := fun i => range (fun z => Q.map (σ i,z));
        capFaces (L 0) (L 1) B P ∧ ∀ i j, Disjoint (range (k ∘ cylinderInMixed A τ d G F i)) (P j) := by
  intro L B
  let T := mixedSurface A τ d G F ∩ {X | ‖X‖ = 1}
  obtain ⟨R,hR,pr⟩ := (hr 0).paths hv
  obtain ⟨S,hS,ps⟩ := (hr 1).paths hv
  have hd := (verticalFamily_rims hv).2
  rw [hR.1,hS.1] at hd
  have hc := hm.circle hR hS pr ps hd ha
  have ret (j) := union_subset (hR.sub j) (hS.sub j)
  have hit (j) : loopSides F j ∩ retainedSheets A τ d ⊆ R j ∪ S j := by
    rintro X ⟨hp|hp,hX⟩
    · rcases hm.side_contact ha j true X hX hp with e|e
      · exact Or.inl (e.symm ▸ (hR.2.1 j).2.2.1)
      · exact Or.inr (e.symm ▸ (hS.2.1 j).2.2.1)
    · rcases hm.side_contact ha (j+1) false X hX hp with e|e
      · exact Or.inl (e.symm ▸ (hR.2.1 j).2.2.2)
      · exact Or.inr (e.symm ▸ (hS.2.1 j).2.2.2)
  have split (j) : polygonLoop F R S j = (R j ∪ S j) ∪ loopSides F j := by
    unfold polygonLoop loopSides
    rw [union_assoc]
    exact union_union_union_comm _ _ _ _
  have dis : Pairwise fun j k => Disjoint (polygonLoop F R S j) (polygonLoop F R S k) := by
    intro j k hjk
    rw [split,split]
    have sep : Disjoint (R j ∪ S j) (R k ∪ S k) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hR.2.2 hjk,
        hd.mono (subset_iUnion _ j) (subset_iUnion _ k)⟩,
        disjoint_union_right.mpr ⟨hd.symm.mono (subset_iUnion _ j) (subset_iUnion _ k),hS.2.2 hjk⟩⟩
    apply disjoint_left.mpr
    rintro X (hj|hj) (hk|hk)
    · exact disjoint_left.mp sep hj hk
    · exact disjoint_left.mp sep hj (hit k ⟨hk,ret j hj⟩)
    · exact disjoint_left.mp sep (hit j ⟨hj,ret k hk⟩) hk
    · exact disjoint_left.mp (loopSides_disjoint hm.halfEmbedding hjk) hj hk
  have eq : T = ⋃ j, polygonLoop F R S j := by
    unfold T
    have two (g : Fin 2 → Set ExteriorAmbient) : (⋃ i, g i) = g 0 ∪ g 1 := by
      ext X
      simp [Fin.exists_fin_two]
    rw [hx.2.2.2,two,hR.1,hS.1]
    ext X
    simp only [mem_union,mem_iUnion,polygonLoop]
    constructor
    · rintro ((⟨j,hj⟩|⟨j,hj⟩)|⟨j,a,hj⟩)
      · exact ⟨j,Or.inl (Or.inl (Or.inl hj))⟩
      · exact ⟨j,Or.inl (Or.inr hj)⟩
      cases a
      · exact ⟨j-1,Or.inr (by simpa using hj)⟩
      · exact ⟨j,Or.inl (Or.inl (Or.inr hj))⟩
    rintro ⟨j,((hj|hj)|hj)|hj⟩
    · exact Or.inl (Or.inl ⟨j,hj⟩)
    · exact Or.inr ⟨j,true,hj⟩
    · exact Or.inl (Or.inr ⟨j,hj⟩)
    · exact Or.inr ⟨j+1,false,hj⟩

  obtain ⟨Q,σ,ep⟩ := loops_parametrize hk _ eq dis hc
  refine ⟨Q,σ,?_⟩
  intro P
  constructor
  · have e : P = fun j => toFilling k (polygonLoop F R S j) := funext ep
    rw [e]
    exact hm.faces hR hS ha hk
  intro i j
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ hz
  rw [show P j = _ from ep j] at hz
  obtain ⟨x,hx',ex⟩ := hz
  obtain rfl := hk.injective ex
  have m : G i p ∈ T := eq.symm.subset (mem_iUnion.mpr ⟨j,hx'⟩)
  exact (hx.1 i p).ne' m.2

end SteklovLean.Realization.Finite.BridgeScale
