module

public import SteklovLean.Realization.Finite.ArticleMatchedRim
public import SteklovLean.Realization.Finite.ArticleMixedExterior
public import SteklovLean.Realization.Finite.ArticleMixedRimPaths
public import SteklovLean.Realization.Finite.ArticleMixedSides
public import SteklovLean.Realization.Finite.ArticlePolygonRimCircles
public import SteklovLean.Realization.Finite.ArticlePolygonSphereCount
public import SteklovLean.Realization.Finite.StackingAmbientBoundary

@[expose] public section

noncomputable section
open Set Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {U : Type} [Fintype U] {b : ℕ} [NeZero b] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U (ZMod b)} {h : collarAtlas A τ d r}
variable {B : U → fullCylinder → ExteriorAmbient} {F : ZMod b → RectMap}

theorem mixedChain.sub {i : Fin 2} {P} (hp : mixedChain h i P) (j) :
    P j ⊆ retainedSheets A τ d := by
  intro X hX
  have hm : X ∈ ⋃ k, P k := mem_iUnion.mpr ⟨j,hX⟩
  rw [← hp.1] at hm
  obtain ⟨θ,hθ,rfl⟩ := hm
  exact mem_iUnion.mpr ⟨i,_,hθ,rfl⟩

theorem mixedAttachment.circle (hm : mixedAttachment A τ d B F)
    {R S : ZMod b → Set ExteriorAmbient} (hR : mixedChain h 0 R) (hS : mixedChain h 1 S)
    (hr : mixedPaths h 0 R) (hs' : mixedPaths h 1 S)
    (hd : Disjoint (⋃ j, R j) (⋃ j, S j))
    (ha : ∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j)
    (j : ZMod b) :
    Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(polygonLoop F R S j)) := by
  let G := bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F
  have he := hm.halfEmbedding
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
    exact fun X hX hp => hm.side_contact ha k a X (union_subset (hR.sub j) (hS.sub j) hX) hp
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

theorem mixedAttachment.circles (hm : mixedAttachment A τ d B F)
    (ha : ∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j)
    (hv : IsClosedEmbedding (verticalFamily A τ d)) (hr : ∀ i, shiftedRim h i)
    (hx : mixedExterior A τ d B F) :
    let S := mixedSurface A τ d B F ∩ {X | ‖X‖ = 1}
    Nat.card (ConnectedComponents ↥S) = b ∧ Nonempty ((Fin b × Circle) ≃ₜ ↥S) := by
  intro T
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

  rw [eq]
  refine ⟨?_,polygon_circle_family _ dis hc⟩
  have hg (j) : IsCompact (polygonLoop F R S j) ∧ IsConnected (polygonLoop F R S j) := by
    let e := (hc j).some
    exact ⟨isCompact_iff_compactSpace.mpr e.compactSpace,
      isConnected_iff_connectedSpace.mpr (e.surjective.connectedSpace e.continuous)⟩
  rw [DistinctRibbon.disjoint_component_count _ (fun j => (hg j).1)
    (fun j => (hg j).2) dis,Nat.card_eq_fintype_card,ZMod.card]

open Filter ForceBallField CompactComplementEnds
open scoped ContDiff
theorem matched_doubling_circles (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K L : ℝ, 0 < r ∧ 0 < K ∧ 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ ambientSeparation A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
        ∃ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) ∧
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
            tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            D.valid a L ∧ (∀ i, h.attached hu hu1 i (G i)) ∧
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) ∧
            mixedAttachment A τ d G (D.patch a) ∧
            let M := mixedSurface A τ d G (D.patch a)
            IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 ∧
              mixedExterior A τ d G (D.patch a) ∧
              let T := M ∩ {X | ‖X‖ = 1}
              Nat.card (ConnectedComponents ↥T) = b ∧ Nonempty ((Fin b × Circle) ≃ₜ ↥T) := by
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_exterior γ b hα hα1
  refine ⟨r,K,L,hr,hK,hL,?_⟩
  filter_upwards [H,matched_shiftedRim γ b hr] with d E R F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,hglue⟩ := E F hF
  obtain ⟨y,hy,_,hrim⟩ := R F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  subst y
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,?_⟩
  intro hu hu1 χ hc he' ht hn hm G D
  obtain ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx⟩ := hglue hu hu1 χ hc he' ht hn hm
  exact ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx,hatt.circles hf hemb (hrim a) hx⟩

end SteklovLean.Realization.Finite.BridgeScale
