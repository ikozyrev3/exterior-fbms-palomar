module

public import SteklovLean.Realization.Finite.ArticleMeridianAssembly
public import SteklovLean.Realization.Finite.ArticleMeridianRim

@[expose] public section

/-! Boundary lifts for arbitrary parametrizations of the filled doubling. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem lift_disjoint_family {X J : Type} [TopologicalSpace X] [NormalSpace X] [Finite J]
    (P : J → Set X) (cl : ∀ j, IsClosed (P j)) (dis : Pairwise fun i j => Disjoint (P i) (P j))
    (u : X → Real.Angle) (lift : ∀ j, ∃ l : C(X,ℝ), ∀ x ∈ P j, (l x : Real.Angle) = u x) :
    ∃ l : C(X,ℝ), ∀ x ∈ ⋃ j, P j, (l x : Real.Angle) = u x := by
  classical
  have step (s : Set J) (hs : s.Finite) :
      ∃ l : C(X,ℝ), ∀ x ∈ ⋃ j ∈ s, P j, (l x : Real.Angle) = u x := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert j s hj hs ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨g,hg⟩ := lift j
      have h : EqOn g l (P j ∩ ⋃ i ∈ s, P i) := by
        intro x hx
        obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp hx.2
        exact (disjoint_left.mp (dis (show j ≠ i by rintro rfl;contradiction)) hx.1 m).elim
      obtain ⟨v,vg,vl⟩ := paste_real (cl j) (hs.isClosed_biUnion (fun i _ => cl i)) g l h
      rw [biUnion_insert]
      refine ⟨v,?_⟩
      rintro x (m|m)
      · rw [vg m,hg _ m]
      rw [vl m,hl _ m]
  simpa using step univ finite_univ

open Classical
variable {U : Type} [Fintype U] {b : ℕ} [NeZero b] {c τ d r κ : ℝ}
    {A : FiniteDoublingData c U (ZMod b)} {G : U → fullCylinder → ExteriorAmbient}
    {F : ZMod b → RectMap} {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    {k : ↥(mixedSurface A τ d G F) → N}

theorem mixedAttachment.rim_lift (hm : mixedAttachment A τ d G F)
    {a : collarAtlas A τ d r}
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hv : IsClosedEmbedding (verticalFamily A τ d)) (hr : ∀ i, shiftedRim a i)
    (hx : mixedExterior A τ d G F) (j : U) (w : HalfCylinder (Real.artanh c) → ℝ)
    (cw : ContinuousOn w {q | (q.1 : ℝ) < (A.fullPole j).val.1})
    (cr : ∀ l, Continuous (rectangleLift a w l)) (u : ExteriorAmbient → Real.Angle)
    (sheet : ∀ i θ, θ ∈ parameterRim A τ d i →
      u (rimMap A τ d i θ) = (w (boundaryCylinderPoint c θ) : Real.Angle) - θ)
    (bridge : ∀ l p, u (F l p) = rectangleAngle a w l p) :
    ∃ l : C(ExteriorAmbient,ℝ), ∀ x ∈ mixedSurface A τ d G F ∩ {X | ‖X‖ = 1},
      (l x : Real.Angle) = u x := by
  let T := mixedSurface A τ d G F ∩ {X | ‖X‖ = 1}
  obtain ⟨R,hR,pr,er⟩ := (hr 0).lifted hv j cw
  obtain ⟨S,hS,ps,es⟩ := (hr 1).lifted hv j cw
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

  change ∃ l : C(ExteriorAmbient,ℝ), ∀ x ∈ T, (l x : Real.Angle) = u x
  rw [eq]
  exact lift_disjoint_family _ (fun l =>
    (isCompact_iff_compactSpace.mpr (hc l).some.compactSpace).isClosed) dis u
    (fun l => hm.lifted_loop hR hS er es hd ha cr l u sheet bridge)

set_option maxHeartbeats 1800000
theorem mixedAttachment.meridian_traces (hm : mixedAttachment A τ d G F)
    (L : seamLifts A τ d) (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hk : IsEmbedding k) (hp : punctureCharts k) (hd : DenseRange k)
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hn : 1/4 ≤ neckScale c) (ctrl : fullShellControl A τ d κ)
    (hS : ∀ i, IsClosed (verticalSheets A τ d i)) (small : smallRimPhase A τ)
    (hr : ∀ i, shiftedRim a i) (hx : mixedExterior A τ d G F)
    (Q : BoundaryCircleParametrization N b (k '' {x | ‖x.val‖ = 1})) :
    let P := ⋃ l, range (mixedBridge G F l)
    let Y := fun i => closure (range (k ∘ sheetInUnion A τ d P i))
    let C := fun l => k ∘ cylinderInMixed A τ d G F l
    let B := fun l => k ∘ patchInMixed A τ d G F (.inr l)
    ∀ j, ∃ u : N → Real.Angle, ContinuousOn u (Y 0 ∪ Y 1 ∪ ⋃ l, range (B l)) ∧
      (∀ l p, C l p ∈ Y 0 ∪ Y 1 → u (C l p) = if l = j then p.2 else 0) ∧
      ∀ i, ∃ l : C(Circle,ℝ), ∀ z, (l z : Real.Angle) = u (Q.map (i,z)) := by
  intro P Y C B j
  obtain ⟨w,cw,hw⟩ := poleDisk_band (A.fullPole j).val
  obtain ⟨u,cu,eu,eb,er⟩ := hm.angular_remainder L h a hc hc1 ht hs hv hk hp hd hg hf hn ctrl
    hS small j w hw cw
  refine ⟨u,cu,eu,?_⟩
  let M := mixedSurface A τ d G F
  let v := Function.extend (Subtype.val : ↥M → ExteriorAmbient) (u ∘ k) 0
  have ev (x : ↥M) : v x.val = u (k x) := Subtype.val_injective.extend_apply _ _ _
  obtain ⟨l,hl⟩ := hm.rim_lift hf hv hr hx j w cw
    (rectangleLift_continuous a w small ht hn ctrl j cw) v
    (fun i θ m => (ev (sheetInUnion A τ d P i ⟨_,m⟩)).trans (er i θ m))
    (fun i p => (ev (patchInMixed A τ d G F (.inr i) p)).trans (eb i p))
  intro i
  have m (z : Circle) : Q.map (i,z) ∈ k '' {x | ‖x.val‖ = 1} :=
    Q.range_eq.subset (mem_range_self _)
  choose x hx ex using m
  have cx : Continuous x := hk.isInducing.continuous_iff.mpr (by
    rw [show k ∘ x = fun z => Q.map (i,z) from funext ex]
    exact Q.continuous.comp (continuous_const.prodMk continuous_id))
  exact ⟨⟨_,l.continuous.comp (continuous_subtype_val.comp cx)⟩,
    fun z => (hl _ ⟨(x z).property,hx z⟩).trans ((ev _).trans (congrArg u (ex z)))⟩

end SteklovLean.Realization.Finite.BridgeScale
