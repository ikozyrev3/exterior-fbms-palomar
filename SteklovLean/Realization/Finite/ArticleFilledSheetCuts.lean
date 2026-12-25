module

public import SteklovLean.Realization.Finite.AnnulusFilledDisk
public import SteklovLean.Realization.Finite.ArticleArcRetraction
public import SteklovLean.Realization.Finite.ArticleCollarAttachment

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

theorem compact_cut_frontier {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : IsOpenEmbedding f) {U : Set X}
    (hc : IsCompact (closure U)) : frontier (f '' U) = f '' frontier U := by
  have sub : frontier (f '' U) ⊆ range f :=
    frontier_subset_closure.trans ((closure_minimal (image_mono subset_closure)
      (hc.image hf.continuous).isClosed).trans (image_subset_range _ _))
  have eq := hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous (f '' U)
  rw [hf.injective.preimage_image] at eq
  rw [← eq,image_preimage_eq_inter_range,inter_eq_self_of_subset_left sub]

def filledCut {T : ℝ} (S : Set (HalfCylinder T)) :
    Set (Filling (M := HalfCylinder T) (J := Unit)) :=
  (ofOriginal '' Sᶜ)ᶜ

def sheetPatch (X : Type) [TopologicalSpace X] :=
  ContractibleSpace X ∧ LocallyPathConnectedSpace X

theorem sheetPatch.homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : sheetPatch X) : sheetPatch Y := by
  let _ := h.2
  exact ⟨e.contractibleSpace_iff.mp h.1,e.locallyPathConnectedSpace⟩

theorem finite_arc_sheetPatch {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ContractibleSpace X] [LocallyPathConnectedSpace X] {J : Type} [Finite J]
    (U : J → Set X) (hop : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (ha : ∀ i, ∃ a : ↥coreAngles → X, IsClosedEmbedding a ∧ range a = frontier (U i)) :
    sheetPatch ↥((⋃ i, U i)ᶜ) := by
  refine ⟨finite_arc_contractible U hop hd ha,?_⟩
  obtain ⟨f,hf,hm,he⟩ := finite_arc_retraction U hop hd ha
  let g : X → ↥((⋃ i, U i)ᶜ) := fun x => ⟨f x,hm x⟩
  have surj : Function.Surjective g := fun x => ⟨x.val,Subtype.ext (he x.val x.property)⟩
  exact (IsQuotientMap.of_surjective_continuous surj (hf.subtype_mk _)).locallyPathConnectedSpace

theorem filledCut_contractible {T : ℝ} {S : Set (HalfCylinder T)} {J : Type} [Finite J]
    (U : J → Set (HalfCylinder T)) (hc : IsCompact (closure Sᶜ)) (eq : Sᶜ = ⋃ i, U i)
    (hop : ∀ i, IsOpen (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (ha : ∀ i, ∃ a : ↥coreAngles → HalfCylinder T, IsClosedEmbedding a ∧
      range a = frontier (U i)) :
    letI := cylinderFilledTopology T
    sheetPatch ↥(filledCut S) := by
  let := cylinderFilledTopology T
  let X := Filling (M := HalfCylinder T) (J := Unit)
  let _ : CompactSpace X := cylinderFilled_compact T
  let _ : T2Space X := cylinderFilled_hausdorff T
  let _ : ContractibleSpace ↥(Metric.closedBall (0 : ℂ) (Real.exp (-T))) :=
    (convex_closedBall _ _).contractibleSpace ⟨0,Metric.mem_closedBall_self (Real.exp_pos _).le⟩
  let _ : ContractibleSpace X := (cylinderFilledDiskHomeomorph T).contractibleSpace
  let f : HalfCylinder T → X := ofOriginal
  have hf : IsOpenEmbedding f := isOpenEmbedding_ofOriginal
    (cylinderSingleEndCharts T) (cylinderSingleEndRadii T)
    (cylinderSingleEndGeometry T).radius_pos (cylinderSingleEndGeometry T).target_eq
  unfold filledCut
  rw [eq,image_iUnion]
  let _ : LocallyPathConnectedSpace ↥(Metric.closedBall (0 : ℂ) (Real.exp (-T))) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace X := (cylinderFilledDiskHomeomorph T).symm.locallyPathConnectedSpace
  apply finite_arc_sheetPatch (fun i => f '' U i) (fun i => hf.isOpenMap _ (hop i))
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact disjoint_left.mp (hd hij) hx (hf.injective e ▸ hy)
  intro i
  obtain ⟨a,he,ea⟩ := ha i
  have hi : U i ⊆ Sᶜ := eq.symm ▸ subset_iUnion U i
  refine ⟨f ∘ a,(hf.continuous.comp he.continuous).isClosedEmbedding
    (hf.injective.comp he.injective),?_⟩
  rw [range_comp,ea,compact_cut_frontier hf
    (hc.of_isClosed_subset isClosed_closure (closure_mono hi))]

open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V] {A : FiniteDoublingData c U V}

theorem filled_half_cut_contractible (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hs : separateShells A τ) (he : exactHalfFrontier A τ d r) (i : Fin 2)
    (hS : IsClosed (verticalSheets A τ d i)) :
    letI := cylinderFilledTopology (Real.artanh c)
    sheetPatch ↥(filledCut (⋃ j, removedRegion A τ d i (.inr j))ᶜ) := by
  let := cylinderFilledTopology (Real.artanh c)
  let W (j : V) := removedRegion A τ d i (.inr j)
  have hsub : ⋃ j, W j ⊆ (verticalSheets A τ d i)ᶜ := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hj.2
  have hr := Real.sqrt_pos.mpr ht
  apply filledCut_contractible W _ (compl_compl _)
  · intro j
    exact (isOpen_lt (centreDistance_continuous hc hc1 _) continuous_const).inter hS.isOpen_compl
  · intro j k hjk
    refine (hs (show (Sum.inr j : U ⊕ V) ≠ .inr k from fun e => hjk (Sum.inr.inj e))).mono ?_ ?_
    · intro q h; exact le_of_lt (show centreDistance (seamPole A (.inr j)) q < 16 * Real.sqrt τ from h.1)
    · intro q h; exact le_of_lt (show centreDistance (seamPole A (.inr k)) q < 16 * Real.sqrt τ from h.1)
  · obtain ⟨a,ha⟩ := he
    intro j
    refine ⟨a.source i j ∘ collarRay (Real.sqrt τ),?_,?_⟩
    · apply ((a.source_lipschitz i j).continuousOn.comp_continuous
        (by unfold collarRay ray; fun_prop) (collarRay_mem hr)).isClosedEmbedding
      intro x y e
      have ee : a.arc i j x = a.arc i j y :=
        congrArg (outerSheet c (doublingSheets τ d A i)) e
      have eq (z : coreAngles) : collarCoord c (A.boundaryAngle j) (a.arc i j z) =
          collarRay (Real.sqrt τ) z := (a.source_spec i j (collarRay_mem hr z)).2.2
      exact collarRay_injective hr ((eq x).symm.trans
        ((congrArg (collarCoord c (A.boundaryAngle j)) ee).trans (eq y)))
    rw [range_comp,collarRay_range hr]
    exact (ha i j).1
  rw [compl_compl]
  exact (verticalDomain_cocompact hc hc1 A hr (doublingSheets τ d A i)).of_isClosed_subset
    isClosed_closure (closure_mono hsub)

theorem filled_vertical_contractible {A : FiniteDoublingData c (Fin 0) V}
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hs : separateShells A τ) (he : exactHalfFrontier A τ d r) (i : Fin 2)
    (hS : IsClosed (verticalSheets A τ d i)) :
    letI := cylinderFilledTopology (Real.artanh c)
    sheetPatch ↥(filledCut (verticalSheets A τ d i)) := by
  have eq : verticalSheets A τ d i = (⋃ j, removedRegion A τ d i (.inr j))ᶜ := by
    ext x
    constructor
    · intro hx hu
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      exact hj.2 hx
    intro hu
    by_contra hx
    have h (j : Fin 0 ⊕ V) : 16 * Real.sqrt τ ≤ centreDistance (seamPole A j) x := by
      cases j with
      | inl k => exact Fin.elim0 k
      | inr j => exact le_of_not_gt fun h => hu (mem_iUnion.mpr ⟨j,h,hx⟩)
    exact hx ⟨fun j => le_trans (by linarith [Real.sqrt_pos.mpr ht]) (h j),
      mem_iInter.mpr fun j => Or.inl (h j)⟩
  rw [eq]
  exact filled_half_cut_contractible hc hc1 ht hs he i hS

theorem genusZero_filled_sheets (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : Fin 2,
      letI := cylinderFilledTopology (Real.artanh (realizationCriticalParameter d))
      sheetPatch ↥(filledCut (verticalSheets (genusZeroNativeData b d)
        (genusZeroWaist b d) d i)) := by
  obtain ⟨r,_,H⟩ := genusZero_exactHalfFrontier b
  filter_upwards [H,genusZero_rimIncidence b,genusZero_proper_cuts b,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d h hs hp he hd hd1 i
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  have sep := he _ le_rfl (genusZeroNativeData b d) (fun i => Fin.elim0 i)
  exact filled_vertical_contractible hc.1 hc.2 (genusZeroWaist_pos b d) hs.1 h i
    (verticalDomain_closed hc.1 hc.2 _ _ _
      (hp.2 i _ (baseAway_closed hc.1 hc.2 _ _) sep).1)


end SteklovLean.Realization.Finite.BridgeScale
