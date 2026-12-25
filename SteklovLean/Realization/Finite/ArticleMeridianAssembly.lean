module

public import SteklovLean.Realization.Finite.ArticleMeridianCaps
public import SteklovLean.Realization.Finite.ArticleMeridianRectangle
public import SteklovLean.Realization.Finite.ArticleMeridianSheet
public import SteklovLean.Realization.Finite.ArticleMixedPieces

@[expose] public section

/-! Transfer the corrected functions to the two sheet closures. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


open Classical
variable {U : Type} [Fintype U] {b : ℕ} [NeZero b] {c τ d r κ : ℝ}
    {A : FiniteDoublingData c U (ZMod b)} {G : U → fullCylinder → ExteriorAmbient}
    {F : ZMod b → RectMap} {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    {k : ↥(mixedSurface A τ d G F) → N}

theorem seamLifts.on_closure (L : seamLifts A τ d) (h : fullGraphs A τ d)
    (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hk : IsEmbedding k) (fin : (range k)ᶜ.Finite)
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hn : 1/4 ≤ neckScale c) (ctrl : fullShellControl A τ d κ)
    (i : Fin 2) (hS : IsClosed (verticalSheets A τ d i)) (j : U)
    (w : HalfCylinder (Real.artanh c) → ℝ)
    (hw : ∀ q : HalfCylinder (Real.artanh c), (q.1 : ℝ) < (A.fullPole j).val.1 →
      (Complex.arg (poleDisk (A.fullPole j).val (ofOriginal q)) : Real.Angle) =
        (w q : Real.Angle) - nativeAngle q) :
    let P := ⋃ l, range (mixedBridge G F l)
    let Y := closure (range (k ∘ sheetInUnion A τ d P i))
    let t : ↥(Icc (0:ℝ) 1) := if i = 0 then 0 else 1
    ∃ u : N → Real.Angle, ContinuousOn u Y ∧
      (∀ l φ, u (k (cylinderInMixed A τ d G F l (t,φ))) = if l = j then φ else 0) ∧
      (∀ l φ, u (k (patchInMixed A τ d G F (.inr l) (t,φ))) = rectangleAngle a w l (t,φ)) ∧
      ∀ θ (m : θ ∈ parameterRim A τ d i),
        u (k (sheetInUnion A τ d P i ⟨boundaryCylinderPoint c θ,m⟩)) =
          (w (boundaryCylinderPoint c θ) : Real.Angle) - θ := by
  intro P Y t
  let S := verticalSheets A τ d i
  let f := sheetInUnion A τ d P i
  have hj : IsClosedEmbedding f := IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (hv.comp (IsClosedEmbedding.sigmaMk (σ := fun l => ↥(verticalSheets A τ d l)) (i := i)))
  let _ := cylinderFilledTopology (Real.artanh c)
  obtain ⟨e,he⟩ := filledCut_closure hS (verticalDomain_cocompact hc hc1 A
    (Real.sqrt_pos.mpr ht) _) hj hk fin
  obtain ⟨v,ev,off⟩ := L.sheet h hc hc1 ht hs hv i j
  let u := Function.extend (Subtype.val : ↥Y → N) (v ∘ e.symm) 0
  have eu (x : ↥Y) : u x.val = v (e.symm x) := Subtype.val_injective.extend_apply _ _ _
  have val (q : ↥S) : u (k (f q)) = v (filledCutInclusion S q) := by
    exact (congrArg u (he q).symm).trans ((eu _).trans (congrArg v (e.symm_apply_apply _)))
  refine ⟨u,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (v.continuous.comp e.symm.continuous).congr (fun x => (eu x).symm)
  · intro l φ
    let q : ↥S := ⟨(h.sourceEdge hc hc1 ht i l φ).2.val,(h.sourceEdge hc hc1 ht i l φ).2.property⟩
    have eq : cylinderInMixed A τ d G F l (t,φ) = f q := by
      apply Subtype.ext
      change G l (t,φ) = verticalFamily A τ d (h.sourceEdge hc hc1 ht i l φ)
      rw [h.sourceEdge_eq hc hc1 ht]
      unfold t
      fin_cases i
      · exact congrFun (hg l).2.1 _
      exact congrFun (hg l).2.2.1 _
    rw [eq,val]
    exact ev l φ
  · intro l φ
    let q : ↥S := ⟨halfSource a i l φ,(a.sourceEdge ht hs i ⟨l,φ⟩).2.property⟩
    have eq : patchInMixed A τ d G F (.inr l) (t,φ) = f q := by
      apply Subtype.ext
      change F l (t,φ) = a.arc i l φ
      unfold t
      fin_cases i
      · exact congrFun (hf l).1 _
      exact congrFun (hf l).2 _
    rw [eq,val,off q (fullTubes_avoid_half a ht hs i l φ),
      hw q.val (halfSource_below a ht hn ctrl j i l φ)]
    exact (rectangleAngle_end a w i l φ).symm
  intro θ m
  exact (val ⟨_,m⟩).trans ((off _ (fullTubes_avoid_boundary hn ctrl θ)).trans
    (hw _ (A.fullPole j).property))

set_option maxHeartbeats 1800000
theorem mixedAttachment.angular_remainder (hm : mixedAttachment A τ d G F)
    (L : seamLifts A τ d) (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hk : IsEmbedding k) (hp : punctureCharts k) (hd : DenseRange k)
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hn : 1/4 ≤ neckScale c) (ctrl : fullShellControl A τ d κ)
    (hS : ∀ i, IsClosed (verticalSheets A τ d i)) (small : smallRimPhase A τ)
    (j : U) (w : HalfCylinder (Real.artanh c) → ℝ)
    (hw : ∀ q : HalfCylinder (Real.artanh c), (q.1 : ℝ) < (A.fullPole j).val.1 →
      (Complex.arg (poleDisk (A.fullPole j).val (ofOriginal q)) : Real.Angle) =
        (w q : Real.Angle) - nativeAngle q)
    (cw : ContinuousOn w {q | (q.1 : ℝ) < (A.fullPole j).val.1}) :
    let P := ⋃ l, range (mixedBridge G F l)
    let Y := fun i => closure (range (k ∘ sheetInUnion A τ d P i))
    let C := fun l => k ∘ cylinderInMixed A τ d G F l
    let B := fun l => k ∘ patchInMixed A τ d G F (.inr l)
    ∃ u : N → Real.Angle, ContinuousOn u (Y 0 ∪ Y 1 ∪ ⋃ l, range (B l)) ∧
      (∀ l p, C l p ∈ Y 0 ∪ Y 1 → u (C l p) = if l = j then p.2 else 0) ∧
      (∀ l p, u (B l p) = rectangleAngle a w l p) ∧
      ∀ i θ (m : θ ∈ parameterRim A τ d i),
        u (k (sheetInUnion A τ d P i ⟨boundaryCylinderPoint c θ,m⟩)) =
          (w (boundaryCylinderPoint c θ) : Real.Angle) - θ := by
  intro P Y C B
  choose v cv full half rim using fun i =>
    L.on_closure h a hc hc1 ht hs hv hk hp.1 hg hf hn ctrl i (hS i) j w hw
  have dis : Disjoint (Y 0) (Y 1) := (hm.pieces hk hp hd hv h a hc hc1 ht hs hg hf).1
  let z := (Y 0).piecewise (v 0) (v 1)
  have vz (i) : EqOn z (v i) (Y i) := by
    fin_cases i
    · exact fun x hx => piecewise_eq_of_mem _ _ _ hx
    exact fun x hx => piecewise_eq_of_notMem _ _ _ (fun m => disjoint_left.mp dis m hx)
  have cz : ContinuousOn z (Y 0 ∪ Y 1) :=
    ((cv 0).congr (vz 0)).union_of_isClosed ((cv 1).congr (vz 1)) isClosed_closure isClosed_closure
  let _ : TopologicalSpace (ZMod b) := ⊥
  let _ : DiscreteTopology (ZMod b) := ⟨rfl⟩
  let E := fun x : ZMod b × coreRectangle => B x.1 x.2
  obtain ⟨emb,sep⟩ := hm.patch_embeddings hk
  have ce : Continuous E := continuous_prod_of_discrete_left.mpr
    (fun l => (emb (.inr l)).continuous)
  have ie : IsClosedEmbedding E := by
    apply ce.isClosedEmbedding
    rintro ⟨l,p⟩ ⟨m,q⟩ e
    change B l p = B m q at e
    by_cases t : l = m
    · subst m
      rw [(emb (.inr l)).injective e]
    exact (disjoint_left.mp (sep (Sum.inr_injective.ne t)) (mem_range_self p) ⟨q,e.symm⟩).elim
  let g := fun x : ZMod b × coreRectangle => rectangleAngle a w x.1 x.2
  have cg : Continuous g := continuous_prod_of_discrete_left.mpr fun l =>
    (Real.Angle.continuous_coe.comp (rectangleLift_continuous a w small ht hn ctrl j cw l)).sub
      (continuous_const (y := (regularPolygonPhase b l : Real.Angle)))
  have edge := hm.patch_contact hk hv h a hc hc1 ht hs hg hf
  have agree (l p i) (m : B l p ∈ Y i) : z (B l p) = rectangleAngle a w l p := by
    rw [vz i m]
    obtain ⟨t,φ⟩ := p
    obtain rfl : t = _ := (edge (.inr l) (t,φ) i).mp m
    exact half i l φ
  obtain ⟨u,cu,eu,eb⟩ := paste_angle_image (show IsClosed (Y 0 ∪ Y 1) from
    isClosed_closure.union isClosed_closure) ie cz cg
      (fun x m => m.elim (agree x.1 x.2 0) (agree x.1 x.2 1))
  have eq : range E = ⋃ l, range (B l) := by
    ext x
    constructor
    · rintro ⟨⟨l,p⟩,rfl⟩
      exact mem_iUnion.mpr ⟨l,p,rfl⟩
    intro m
    obtain ⟨l,p,rfl⟩ := mem_iUnion.mp m
    exact ⟨(l,p),rfl⟩
  rw [eq] at cu
  have onY (i x) (m : x ∈ Y i) : u x = v i x := by
    apply Eq.trans _ (vz i m)
    apply eu
    fin_cases i
    · exact .inl m
    exact .inr m
  have ends (l p i) (m : C l p ∈ Y i) : u (C l p) = if l = j then p.2 else 0 := by
    rw [onY i _ m]
    obtain ⟨t,φ⟩ := p
    obtain rfl : t = _ := (edge (.inl l) (t,φ) i).mp m
    exact full i l φ
  refine ⟨u,cu,fun l p m => m.elim (ends l p 0) (ends l p 1),fun l p => eb (l,p),?_⟩
  intro i θ m
  exact (onY i _ (subset_closure ⟨⟨_,m⟩,rfl⟩)).trans (rim i θ m)

end SteklovLean.Realization.Finite.BridgeScale
