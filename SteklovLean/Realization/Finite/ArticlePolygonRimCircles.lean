module

public import SteklovLean.Realization.Finite.ArticleCollarQuotient
public import SteklovLean.Realization.Finite.ArticleFourArcCircle
public import SteklovLean.Realization.Finite.ArticlePolygonRimPaths

@[expose] public section

/-! The sphere intersection of the actual polygon assembly is a family of circles. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds
variable {b : ℕ} [NeZero b] {τ d r : ℝ}

theorem polygonLoop_circle {h : collarAtlas (genusZeroNativeData b d) τ d r}
    {R S : ZMod b → Set ExteriorAmbient} (hR : rimChain h 0 R) (hS : rimChain h 1 S)
    (hr : rimPaths h 0 R) (hs' : rimPaths h 1 S)
    (hd : Disjoint (⋃ j, R j) (⋃ j, S j))
    {F : ZMod b → RectMap}
    (he : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F))
    (ha : ∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j)
    (ht : 0 < τ) (hs : separateShells (genusZeroNativeData b d) τ)
    (att : realizesAttachment (retainedSheets (genusZeroNativeData b d) τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F)) (j : ZMod b) :
    Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(polygonLoop F R S j)) := by
  let G := bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F
  have e := attachment_inter
    (fun p => (congrFun (ha p.1).1 p.2).symm ▸ h.arc_retained ht hs p.1 0 p.2)
    (fun p => (congrFun (ha p.1).2 p.2).symm ▸ h.arc_retained ht hs p.1 1 p.2) att
  have sub {i : Fin 2} {P} (hp : rimChain h i P) :
      P j ⊆ retainedSheets (genusZeroNativeData b d) τ d := by
    intro X hX
    have hm : X ∈ ⋃ k, P k := mem_iUnion.mpr ⟨j,hX⟩
    rw [← hp.1] at hm
    obtain ⟨θ,hθ,rfl⟩ := hm
    exact mem_iUnion.mpr ⟨i,_,hθ,rfl⟩
  have side (k : ZMod b) (a : Bool) :
      ∃ p : Path (h.arc 0 k (sideAngle a)) (h.arc 1 k (sideAngle a)),
        Function.Injective p ∧ range p = range (rectangleSide (F k) a) ∧
        ∀ X ∈ R j ∪ S j, X ∈ range p →
          X = h.arc 0 k (sideAngle a) ∨ X = h.arc 1 k (sideAngle a) := by
    let z : Σ _ : ZMod b, ↥coreAngles := ⟨k,sideAngle a⟩
    let p : Path (h.arc 0 k (sideAngle a)) (h.arc 1 k (sideAngle a)) := {
      toFun := fun t => G (t,z)
      continuous_toFun := he.continuous.comp (continuous_id.prodMk continuous_const)
      source' := congrFun (ha k).1 _
      target' := congrFun (ha k).2 _ }
    refine ⟨p,fun x y hxy => congrArg Prod.fst (he.injective hxy),rfl,?_⟩
    rintro _ hm ⟨t,rfl⟩
    have mem : G (t,z) ∈ range G ∩ retainedSheets (genusZeroNativeData b d) τ d :=
      ⟨mem_range_self _,union_subset (sub hR) (sub hS) hm⟩
    have hit : G (t,z) ∈ range (endEdge G) ∪ range (startEdge G) := e ▸ mem
    rcases hit with ⟨w,hw⟩|⟨w,hw⟩
    · have eq : (1,w) = (t,z) := he.injective hw
      have hu : t = 1 := congrArg Prod.fst eq.symm
      exact Or.inr (hu.symm ▸ p.target)
    · have eq : (0,w) = (t,z) := he.injective hw
      have hu : t = 0 := congrArg Prod.fst eq.symm
      exact Or.inl (hu.symm ▸ p.source)
  obtain ⟨p,hp,ep⟩ := hr j
  obtain ⟨v,hv,ev⟩ := hs' j
  obtain ⟨u,hu,eu,mu⟩ := side j true
  obtain ⟨q,hq,eq,mq⟩ := side (j+1) false
  unfold polygonLoop
  rw [← ep,← ev,← eu,← eq]
  apply four_arc_circle p q u v hp hq hu hv
  · rw [ep,ev]
    exact hd.mono (subset_iUnion _ j) (subset_iUnion _ j)
  · rw [eq,eu]
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have E : (y,(⟨j,sideAngle true⟩ : Σ _ : ZMod b, ↥coreAngles)) =
        (x,(⟨j+1,sideAngle false⟩ : Σ _ : ZMod b, ↥coreAngles)) := he.injective hy
    have h' : (sideAngle true).val = (sideAngle false).val := congrArg (fun z => z.2.2.val) E
    simp [sideAngle,edgeAngle] at h'
    linarith [Real.pi_pos]
  · rw [ep,ev]
    exact mu
  · rw [ep,ev]
    exact mq

theorem polygon_circle_family (P : ZMod b → Set ExteriorAmbient)
    (hd : Pairwise fun j k => Disjoint (P j) (P k))
    (hc : ∀ j, Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(P j))) :
    Nonempty ((Fin b × Circle) ≃ₜ ↥(⋃ j, P j)) := by
  let σ := (ZMod.finEquiv b).toEquiv
  let e (j) : Circle ≃ₜ ↥(P j) :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm.trans (hc j).some
  let f (p : Fin b × Circle) : ExteriorAmbient := e (σ p.1) p.2
  have cont : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact continuous_subtype_val.comp (e (σ i)).continuous
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hi : i = j := by
      by_contra hn
      have hy : f (j,y) ∈ P (σ j) := (e (σ j) y).property
      rw [← h] at hy
      exact disjoint_left.mp (hd (σ.injective.ne hn)) (e (σ i) x).property hy
    subst j
    exact Prod.ext rfl ((e (σ i)).injective (Subtype.ext h))
  have eq : range f = ⋃ j, P j := by
    ext Z
    constructor
    · rintro ⟨⟨i,x⟩,rfl⟩
      exact mem_iUnion.mpr ⟨σ i,(e (σ i) x).property⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := σ.surjective j
    obtain ⟨x,hx⟩ := (e (σ i)).surjective ⟨Z,hj⟩
    exact ⟨(i,x),congrArg Subtype.val hx⟩
  exact ⟨(cont.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr eq)⟩


end SteklovLean.Realization.Finite.BridgeScale
