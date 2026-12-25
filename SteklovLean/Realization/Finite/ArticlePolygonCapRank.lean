module

public import SteklovLean.Realization.Finite.ArticleCapFaces
public import SteklovLean.Realization.Finite.ArticleFilledBand
public import SteklovLean.Realization.Finite.ArticleIntrinsicRank
public import SteklovLean.Realization.Finite.ArticlePolygonLoops
public import SteklovLean.Realization.Finite.ArticleSheetCaps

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

open ForceBallField
variable {b : ℕ} [NeZero b] {M : Set ExteriorAmbient} {N : Type} [TopologicalSpace N]
    {k : ↥M → N}

def toFilling (k : ↥M → N) (R : Set ExteriorAmbient) := k '' (Subtype.val ⁻¹' R)


theorem toFilling_homeomorph (hk : IsEmbedding k) {R : Set ExteriorAmbient} (hr : R ⊆ M) :
    Nonempty (↥R ≃ₜ ↥(toFilling k R)) := by
  let e : ↥R → ↥M := Set.inclusion hr
  have he : IsEmbedding e := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    IsEmbedding.subtypeVal
  have eq : range (k ∘ e) = toFilling k R := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,x.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x.val,hx⟩,rfl⟩
  exact ⟨(hk.comp he).toHomeomorph.trans (Homeomorph.setCongr eq)⟩

theorem toFilling_path (hk : IsEmbedding k) {R : Set ExteriorAmbient} (hr : R ⊆ M)
    (hp : IsPathConnected R) : IsPathConnected (toFilling k R) := by
  have := isPathConnected_iff_pathConnectedSpace.mp hp
  exact isPathConnected_iff_pathConnectedSpace.mpr (toFilling_homeomorph hk hr).some.pathConnectedSpace

theorem loops_parametrize (hk : IsEmbedding k) (P : ZMod b → Set ExteriorAmbient)
    (eq : M ∩ {X | ‖X‖ = 1} = ⋃ j, P j)
    (hd : Pairwise fun i j => Disjoint (P i) (P j))
    (hc : ∀ i, Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(P i))) :
    ∃ A : BoundaryCircleParametrization N b (k '' {x | ‖x.val‖ = 1}),
      ∃ σ : ZMod b ≃ Fin b, ∀ j, range (fun z => A.map (σ j,z)) = toFilling k (P j) := by
  let σ := (ZMod.finEquiv b).toEquiv
  have sub (j) : P j ⊆ M := (subset_iUnion P j).trans (eq.symm.subset.trans inter_subset_left)
  let e (j) := ((AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm.trans
    (hc j).some).trans (toFilling_homeomorph hk (sub j)).some
  let f (p : Fin b × Circle) : N := e (σ p.1) p.2
  have cont : Continuous f := continuous_prod_of_discrete_left.mpr
    (fun i => continuous_subtype_val.comp (e (σ i)).continuous)
  have dis : Pairwise fun i j => Disjoint (toFilling k (P i)) (toFilling k (P j)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    obtain rfl := hk.injective h
    exact disjoint_left.mp (hd ne) hx hy
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hi : i = j := by
      by_contra hn
      have hy : f (j,y) ∈ toFilling k (P (σ j)) := (e (σ j) y).property
      rw [← h] at hy
      exact disjoint_left.mp (dis (σ.injective.ne hn)) (e (σ i) x).property hy
    subst j
    exact Prod.ext rfl ((e (σ i)).injective (Subtype.ext h))
  have rng (i) : range (fun z => f (i,z)) = toFilling k (P (σ i)) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (e (σ i) z).property
    intro hy
    obtain ⟨z,hz⟩ := (e (σ i)).surjective ⟨y,hy⟩
    exact ⟨z,congrArg Subtype.val hz⟩
  have total : range f = k '' {x | ‖x.val‖ = 1} := by
    have e' : range f = ⋃ i, toFilling k (P i) := by
      ext y
      constructor
      · rintro ⟨⟨i,z⟩,rfl⟩
        exact mem_iUnion.mpr ⟨σ i,(e (σ i) z).property⟩
      intro hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      obtain ⟨i,rfl⟩ := σ.surjective j
      obtain ⟨z,rfl⟩ := (rng i).symm.subset hj
      exact ⟨(i,z),rfl⟩
    rw [e']
    unfold toFilling
    rw [← image_iUnion,← preimage_iUnion,← eq]
    exact congrArg (k '' ·) (Set.ext fun x => ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩)
  refine ⟨⟨f,cont,inj,total⟩,σ.symm,fun j => ?_⟩
  exact (rng (σ.symm j)).trans (by rw [σ.apply_symm_apply])

variable {τ d r : ℝ} {a : collarAtlas (genusZeroNativeData b d) τ d r}
    {R S : ZMod b → Set ExteriorAmbient} {F : ZMod b → RectMap}

theorem polygon_cap_faces (hR : rimChain a 0 R) (hS : rimChain a 1 S)
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F))
    (k : ↥(retainedSheets (genusZeroNativeData b d) τ d ∪ ⋃ j, range (F j)) → N)
    (hk : IsEmbedding k) :
    let A := genusZeroNativeData b d
    let L := fun i => closure (range (k ∘ sheetInUnion A τ d (⋃ j, range (F j)) i))
    let B := fun j => range (k ∘ bandInUnion A τ d F j)
    capFaces (L 0) (L 1) B (fun j => toFilling k (polygonLoop F R S j)) := by
  intro A L B
  let M := retainedSheets A τ d ∪ ⋃ j, range (F j)
  have rim {i : Fin 2} {P} (h : rimChain a i P) (j) :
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
      exact .inr (mem_iUnion.mpr ⟨j,(t,sideAngle s),rfl⟩)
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

theorem rectangle_sheetPatch : sheetPatch coreRectangle := by
  have i : ContractibleSpace ↥(Icc (0:ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace ⟨0,by simp⟩
  have a : ContractibleSpace ↥coreAngles :=
    (convex_Icc _ _).contractibleSpace ⟨0,by constructor <;> linarith [Real.pi_pos]⟩
  have l : LocallyPathConnectedSpace ↥(Icc (0:ℝ) 1) := (convex_Icc _ _).locallyPathConnectedSpace
  have m : LocallyPathConnectedSpace ↥coreAngles := (convex_Icc _ _).locallyPathConnectedSpace
  exact ⟨inferInstance,inferInstance⟩

theorem rectangle_contact_path {B : coreRectangle → N} (hc : Continuous B)
    {L : Set N} (t : Icc (0:ℝ) 1) (e : ∀ p, B p ∈ L ↔ p.1 = t) :
    IsPathConnected (L ∩ range B) := by
  have eq : L ∩ range B = range (fun z => B (t,z)) := by
    ext y
    constructor
    · rintro ⟨h,⟨⟨s,z⟩,rfl⟩⟩
      obtain rfl : s = t := (e _).mp h
      exact ⟨z,rfl⟩
    rintro ⟨z,rfl⟩
    exact ⟨(e _).mpr rfl,mem_range_self _⟩
  have a : ContractibleSpace ↥coreAngles :=
    (convex_Icc _ _).contractibleSpace ⟨0,by constructor <;> linarith [Real.pi_pos]⟩
  rw [eq]
  exact isPathConnected_range (hc.comp (continuous_const.prodMk continuous_id))

set_option maxHeartbeats 1800000
theorem polygon_marked_rank (hR : rimChain a 0 R) (hS : rimChain a 1 S)
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F))
    (hd : Pairwise fun i j => Disjoint (polygonLoop F R S i) (polygonLoop F R S j))
    (hc : ∀ i, Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(polygonLoop F R S i)))
    (bands : filledBands (genusZeroNativeData b d) τ d F) :
    let M := retainedSheets (genusZeroNativeData b d) τ d ∪ ⋃ j, range (F j)
    M ∩ {X | ‖X‖ = 1} = ⋃ j, polygonLoop F R S j →
    sheetCaps M (Fin 2) b → markedCapRank {x : ↥M | ‖x.val‖ = 1} 0 := by
  intro M eq caps
  obtain ⟨p,r',hr,ht,dis,c,t,_,o,dense,atlas,_⟩ := caps
  let _ := fillingTopology p (fun _ => r')
  let Y := Filling (M := ↥M) (J := Fin 2)
  let f : ↥M → Y := ofOriginal
  have hp : punctureCharts f := filling_punctureCharts p _ (fun _ => hr) ht dis
  obtain ⟨A,σ,ep⟩ := loops_parametrize o.isEmbedding _ eq hd hc
  rw [markedCapRank_iff _ o.isEmbedding dense hp A,Nat.cast_zero]
  obtain ⟨hs,st,cov,hb,bd,contact⟩ := bands Y f o.isEmbedding hp dense
  have faces := polygon_cap_faces hR hS ha he f o.isEmbedding
  refine capped_faces_rank A atlas faces st bd ?_ cov ?_ σ ep
  · intro j
    exact ⟨rectangle_contact_path (hb j).continuous _ (fun p => contact j p 0),
      rectangle_contact_path (hb j).continuous _ (fun p => contact j p 1)⟩
  rintro (i|j)
  · fin_cases i
    · exact ⟨isClosed_closure,hs 0⟩
    exact ⟨isClosed_closure,hs 1⟩
  exact ⟨(hb j).isClosed_range,sheetPatch.homeomorph (hb j).isEmbedding.toHomeomorph
    rectangle_sheetPatch⟩

end SteklovLean.Realization.Finite.BridgeScale
