module

public import SteklovLean.Realization.Finite.ArticleMeridianOther
public import SteklovLean.Realization.Finite.ArticleSheetClosure

@[expose] public section

/-! Simultaneous correction on a filled sheet, supported near the full seams. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem extend_zero_outside {X Y : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] {e : Y → X} (he : IsClosedEmbedding e)
    {O : Set X} (ho : IsOpen O) (hm : ∀ y, e y ∈ O) (f : C(Y,ℝ)) :
    ∃ g : C(X,ℝ), (∀ y, g (e y) = f y) ∧ ∀ x ∉ O, g x = 0 := by
  have hc := ho.isClosed_compl.isClosedEmbedding_subtypeVal
  have hi := he.sumElim hc (he.injective.sumElim hc.injective
    (fun y z eq => z.property (eq ▸ hm y)))
  let F : C(Y ⊕ ↥(Oᶜ),ℝ) := ⟨Sum.elim f (fun _ => 0),f.continuous.sumElim continuous_const⟩
  obtain ⟨g,_,hg⟩ := F.exists_extension_forall_mem_of_isClosedEmbedding
    (fun _ => mem_univ _) univ_nonempty hi
  exact ⟨g,fun y => congrFun hg (.inl y),fun x hx => congrFun hg (.inr ⟨x,hx⟩)⟩

variable {U V : Type} [Fintype U] [Fintype V] {c τ d : ℝ}
variable {A : FiniteDoublingData c U V}

def fullTubes (A : FiniteDoublingData c U V) (τ : ℝ) :=
  ⋃ k : U, {q | centreDistance (A.fullPole k).val q < 16*Real.sqrt τ}

open Classical in
theorem seamLifts.sheet (L : seamLifts A τ d) (h : fullGraphs A τ d)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)
    (he : IsClosedEmbedding (verticalFamily A τ d)) (i : Fin 2) (j : U) :
    letI := cylinderFilledTopology (Real.artanh c)
    let S := verticalSheets A τ d i
    ∃ u : C(↥(filledCut S),Real.Angle),
      (∀ k φ, u (filledCutInclusion S
        ⟨(h.sourceEdge hc hc1 ht i k φ).2.val,(h.sourceEdge hc hc1 ht i k φ).2.property⟩) =
        if k = j then φ else 0) ∧
      ∀ q : ↥S, q.val ∉ fullTubes A τ →
        u (filledCutInclusion S q) = (Complex.arg (poleDisk (A.fullPole j).val
          (ofOriginal q.val)) : Real.Angle) := by
  let T := Real.artanh c
  let _ := cylinderFilledTopology T
  intro S
  let X := Filling (M := HalfCylinder T) (J := Unit)
  let _ : CompactSpace X := cylinderFilled_compact T
  let _ : T2Space X := cylinderFilled_hausdorff T
  let _ : TopologicalSpace U := ⊥
  let _ : DiscreteTopology U := ⟨rfl⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have ho := isOpenEmbedding_ofOriginal (cylinderSingleEndCharts T)
    (cylinderSingleEndRadii _) (cylinderSingleEndGeometry _).radius_pos
    (cylinderSingleEndGeometry _).target_eq
  let q := fun k φ => (h.sourceEdge hc hc1 ht i k φ).2.val
  let e : U × Real.Angle → X := fun x => ofOriginal (q x.1 x.2)
  have ce : Continuous e := by
    rw [continuous_prod_of_discrete_left]
    intro k
    apply ho.continuous.comp
    have hR : Continuous (fullRay (4*Real.sqrt τ)) :=
      (continuous_const.mul Real.Angle.continuous_cos).prodMk
        (continuous_const.mul Real.Angle.continuous_sin)
    apply (h hc hc1 i k).choose_spec.choose_spec.1.comp_continuous hR
    intro φ
    apply fullCircle_subset (Real.sqrt_pos.mpr ht)
    rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
    exact mem_range_self _
  have emb : IsClosedEmbedding e := by
    apply ce.isClosedEmbedding
    rintro ⟨k,φ⟩ ⟨l,ψ⟩ a
    have eq : q k φ = q l ψ := ofOriginal_injective a
    have b : h.circle hc hc1 i k φ = h.circle hc hc1 i l ψ := by
      rw [← h.sourceEdge_eq hc hc1 ht,← h.sourceEdge_eq hc hc1 ht]
      exact congrArg (outerSheet c (doublingSheets τ d A i)) eq
    have m := (h.family_embedding hc hc1 ht hs he).injective
      (a₁ := ((i,k),φ)) (a₂ := ((i,l),ψ)) b
    exact congrArg (fun x => (x.1.2,x.2)) m
  let O : Set X := ofOriginal '' fullTubes A τ
  have op : IsOpen O := ho.isOpenMap _ (isOpen_iUnion fun k =>
    isOpen_lt (centreDistance_continuous hc hc1 _) continuous_const)
  have inside (x) : e x ∈ O := by
    refine ⟨q x.1 x.2,mem_iUnion.mpr ⟨x.1,?_⟩,rfl⟩
    have m : fullRay (4*Real.sqrt τ) x.2 ∈ fullAnnulus (Real.sqrt τ) := by
      apply fullCircle_subset (Real.sqrt_pos.mpr ht)
      rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
      exact mem_range_self _
    exact ((h hc hc1 i x.1).choose_spec.choose_spec.2.2.1 m).2.trans_lt
      (by linarith [Real.sqrt_pos.mpr ht])
  choose f hf using L h hc hc1 ht i j
  let F : C(U × Real.Angle,ℝ) := ⟨fun x => f x.1 x.2,
    continuous_prod_of_discrete_left.mpr fun k => (f k).continuous⟩
  obtain ⟨g,onE,off⟩ := extend_zero_outside emb op inside F
  let p := (A.fullPole j).val
  have nz (x : ↥(filledCut S)) : poleDisk p x.val ≠ 0 := by
    intro a
    apply x.property
    refine ⟨p,?_,((poleDisk_zero p _).mp a).symm⟩
    intro m
    have b : Real.sqrt τ ≤ centreDistance p p := m.1 (.inl j)
    exact (Real.sqrt_pos.mpr ht).not_ge (by simpa [centreDistance] using b)
  let u := fun x : ↥(filledCut S) => (Complex.arg (poleDisk p x.val) : Real.Angle) -
    (g x.val : Real.Angle)
  have cu : Continuous u := by
    refine Continuous.sub (continuous_iff_continuousAt.mpr fun x => ?_)
      (Real.Angle.continuous_coe.comp (g.continuous.comp continuous_subtype_val))
    exact (Complex.continuousAt_arg_coe_angle (nz x)).comp
      (f := fun x : ↥(filledCut S) => poleDisk p x.val)
      ((poleDisk_continuous p).comp continuous_subtype_val).continuousAt
  refine ⟨⟨u,cu⟩,?_,?_⟩
  · intro k φ
    change (Complex.arg (poleDisk p (ofOriginal (q k φ))) : Real.Angle) -
      (g (e (k,φ)) : Real.Angle) = _
    rw [onE]
    change _ - (f k φ : Real.Angle) = _
    rw [hf]
    exact sub_sub_cancel _ _
  intro x hx
  have m : ofOriginal x.val ∉ O := by
    rintro ⟨z,hz,eq⟩
    exact hx (ofOriginal_injective eq ▸ hz)
  change _ - (g (ofOriginal x.val) : Real.Angle) = _
  rw [off _ m,Real.Angle.coe_zero,sub_zero]
  rfl

theorem fullTubes_avoid_boundary {κ : ℝ} (hn : 1/4 ≤ neckScale c)
    (hc : fullShellControl A τ d κ) (θ : Real.Angle) :
    boundaryCylinderPoint c θ ∉ fullTubes A τ := by
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  let p := (A.fullPole k).val
  have b := ambient_chord_lower hn p (boundaryCylinderPoint c θ)
  have m : 400*Real.sqrt τ < (p.1 : ℝ) - Real.artanh c := (hc 0 k).1
  change centreDistance p (boundaryCylinderPoint c θ) < 16*Real.sqrt τ at hk
  unfold centreDistance at hk
  let α : Real.Angle := p.2
  change |Real.artanh c - (p.1 : ℝ)| + angleChord (θ - α) ≤ _ at b
  linarith [neg_le_abs (Real.artanh c - (p.1 : ℝ)),
    show 0 ≤ angleChord (θ - α) from norm_nonneg _,Real.sqrt_nonneg τ]

theorem fullTubes_avoid_half {r : ℝ} (a : collarAtlas A τ d r)
    (ht : 0 < τ) (hs : separateShells A τ) (i : Fin 2) (j : V) (φ : ↥coreAngles) :
    a.source i j (collarRay (Real.sqrt τ) φ) ∉ fullTubes A τ := by
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  have b := (a.source_spec i j (collarRay_mem (Real.sqrt_pos.mpr ht) φ)).2.1
  apply disjoint_left.mp (hs (show (Sum.inl k : U ⊕ V) ≠ .inr j by simp))
    (show centreDistance (A.fullPole k).val _ ≤ 16*Real.sqrt τ from le_of_lt hk)
  exact b.trans (by linarith [Real.sqrt_pos.mpr ht])

end SteklovLean.Realization.Finite.BridgeScale
