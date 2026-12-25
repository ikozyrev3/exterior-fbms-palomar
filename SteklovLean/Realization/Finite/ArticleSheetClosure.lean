module

public import SteklovLean.Realization.Finite.ArticleFilledSheetCuts
public import SteklovLean.Realization.Finite.ArticlePolygonSheetEmbedding
public import SteklovLean.Realization.Finite.ArticlePunctureLimit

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

variable {X Y Z N : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace N] [CompactSpace Y] [T2Space Y] [CompactSpace N] [T2Space N]

theorem one_end_closure {i : X → Y} {j : X → Z} {k : Z → N}
    (hi : IsEmbedding i) (hd : DenseRange i) (hp : punctureCharts i)
    (hs : (range i)ᶜ.Subsingleton) (hj : IsClosedEmbedding j)
    (hk : IsEmbedding k) (hf : (range k)ᶜ.Finite) :
    ∃ e : Y ≃ₜ ↥(closure (range (k ∘ j))), ∀ x, (e (i x)).val = k (j x) := by
  let C := closure (range (k ∘ j))
  let _ : CompactSpace ↥C := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let g : X → ↥C := fun x => ⟨k (j x),subset_closure (mem_range_self (f := k ∘ j) x)⟩
  have hg : IsEmbedding g := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (hk.comp hj.isEmbedding)
  have eq : Subtype.val '' range g = range (k ∘ j) := by rw [← range_comp]; rfl
  have hc : DenseRange g := by
    intro y
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,eq]
    exact y.property
  have sub : (range g)ᶜ ⊆ Subtype.val ⁻¹' (range k)ᶜ := by
    intro y hy
    change y.val ∉ range k
    rintro ⟨z,hz⟩
    have hm : z ∈ closure (range j) := by
      rw [hk.closure_eq_preimage_closure_image,← range_comp,mem_preimage,hz]
      exact y.property
    rw [hj.isClosed_range.closure_eq] at hm
    obtain ⟨x,rfl⟩ := hm
    exact hy ⟨x,Subtype.ext hz⟩
  have fin := (hf.preimage (Subtype.val_injective.injOn)).subset sub
  obtain ⟨f,hcont,ef⟩ := punctureCharts.extension hi hd hg hp fin
  have avoid (y : Y) (x : X) (he : f y = g x) : y = i x := by
    have di : IsDenseInducing i := ⟨hi.isInducing,hd⟩
    have := di.comap_nhds_neBot y
    have ht : Tendsto i (comap i (𝓝 y)) (𝓝 y) := tendsto_comap
    have ht' := (hcont.tendsto y).comp ht
    rw [show f ∘ i = g from funext ef,he] at ht'
    exact tendsto_nhds_unique ht (hi.continuous.continuousAt.tendsto.comp
      (hg.isInducing.tendsto_nhds_iff.mpr ht'))
  have inj : Function.Injective f := by
    intro y z e
    by_cases hy : y ∈ range i
    · obtain ⟨x,rfl⟩ := hy
      exact (avoid z x (e.symm.trans (ef x))).symm
    by_cases hz : z ∈ range i
    · obtain ⟨x,rfl⟩ := hz
      exact avoid y x (e.trans (ef x))
    exact hs hy hz
  have surj : Function.Surjective f := fun z =>
    closure_minimal (show range g ⊆ range f by rintro _ ⟨x,rfl⟩; exact ⟨i x,ef x⟩)
      (isCompact_range hcont).isClosed (hc z)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,surj⟩) hcont,
    fun x => congrArg Subtype.val (ef x)⟩

omit [TopologicalSpace X] [CompactSpace Y] [T2Space Y] in
theorem one_end_dense {i : X → Y} (hp : punctureCharts i) (hs : (range i)ᶜ.Subsingleton) :
    DenseRange i := by
  intro y
  by_cases h : y ∈ range i
  · exact subset_closure h
  obtain ⟨e,he,hz⟩ := hp.2 y h
  rw [mem_closure_iff]
  intro U ho hu
  have op := e.isOpen_image_of_subset_source (ho.inter e.open_source) inter_subset_right
  obtain ⟨_,⟨z,⟨hzu,_⟩,rfl⟩,hn⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _
    op ⟨e y,y,⟨hu,he⟩,rfl⟩
  refine ⟨z,hzu,?_⟩
  by_contra hh
  exact hn ((congrArg e (hs hh h)).trans hz)

omit [CompactSpace Y] [T2Space Y] in
theorem local_complex_chart {S : Set Y} (y : S) (h : S ∈ 𝓝 y.val)
    (e : OpenPartialHomeomorph Y ℂ) (he : y.val ∈ e.source) (hz : e y.val = 0) :
    ∃ g : OpenPartialHomeomorph (↥S) ℂ, y ∈ g.source ∧ g y = 0 := by
  let W := interior S
  let p : W := ⟨y.val,mem_interior_iff_mem_nhds.mpr h⟩
  let _ : Nonempty W := ⟨p⟩
  let j := Set.inclusion (show W ⊆ S from interior_subset)
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val)
  let u := hj.toOpenPartialHomeomorph j
  let v := (show IsOpen W from isOpen_interior).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    Subtype.val
  have hu : p ∈ u.source := by
    rw [show u.source = univ from hj.toOpenPartialHomeomorph_source _]
    trivial
  have hv : p ∈ v.source := by
    rw [show v.source = univ from isOpen_interior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _]
    trivial
  have eq : u.symm y = p := u.left_inv hu
  refine ⟨u.symm.trans (v.trans e),⟨u.map_source hu,?_⟩,?_⟩
  · change u.symm y ∈ (v.trans e).source
    rw [eq]
    exact ⟨hv,he⟩
  change e (v (u.symm y)) = 0
  rw [eq]
  exact hz

variable {T : ℝ}

def filledCutInclusion (S : Set (HalfCylinder T)) (x : S) : ↥(filledCut S) :=
  ⟨ofOriginal x.val,by
    rintro ⟨z,hz,eq⟩
    exact hz (ofOriginal_injective eq ▸ x.property)⟩

theorem filledCut_closure {S : Set (HalfCylinder T)} (hS : IsClosed S)
    (hc : IsCompact (closure Sᶜ)) {j : ↥S → Z} {k : Z → N} (hj : IsClosedEmbedding j)
    (hk : IsEmbedding k) (hf : (range k)ᶜ.Finite) :
    letI := cylinderFilledTopology T
    ∃ e : ↥(filledCut S) ≃ₜ ↥(closure (range (k ∘ j))),
      ∀ x, (e (filledCutInclusion S x)).val = k (j x) := by
  let := cylinderFilledTopology T
  let W := Filling (M := HalfCylinder T) (J := Unit)
  let _ : CompactSpace W := cylinderFilled_compact T
  let _ : T2Space W := cylinderFilled_hausdorff T
  let f : HalfCylinder T → W := ofOriginal
  have ho : IsOpenEmbedding f := isOpenEmbedding_ofOriginal
    (cylinderSingleEndCharts T) (cylinderSingleEndRadii T)
    (cylinderSingleEndGeometry T).radius_pos (cylinderSingleEndGeometry T).target_eq
  have hp : punctureCharts f := filling_punctureCharts (cylinderSingleEndCharts T)
    (cylinderSingleEndRadii T) (cylinderSingleEndGeometry T).radius_pos
    (cylinderSingleEndGeometry T).target_eq (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  have cl : IsClosed (filledCut S) := (ho.isOpenMap _ hS.isOpen_compl).isClosed_compl
  let _ : CompactSpace ↥(filledCut S) := isCompact_iff_compactSpace.mp cl.isCompact
  let i := filledCutInclusion S
  have hi : IsEmbedding i := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (ho.isEmbedding.comp IsEmbedding.subtypeVal)
  have miss (y : filledCut S) (hy : y ∉ range i) : y.val ∉ range f := by
    rintro ⟨x,hx⟩
    have hxS : x ∈ S := by
      by_contra h
      exact y.property ⟨x,h,hx⟩
    exact hy ⟨⟨x,hxS⟩,Subtype.ext hx⟩
  have single : (range i)ᶜ.Subsingleton := by
    have e (x : filledCut S) (hx : x ∉ range i) : x.val = puncture () := by
      have h := miss x hx
      change x.val ∉ range (ofOriginal : HalfCylinder T → W) at h
      rw [cylinderFilled_original_range] at h
      exact not_not.mp h
    exact fun x hx y hy => Subtype.ext ((e x hx).trans (e y hy).symm)
  have pi : punctureCharts i := by
    refine ⟨single.finite,?_⟩
    intro y hy
    obtain ⟨e,he,hz⟩ := hp.2 _ (miss y hy)
    refine local_complex_chart y ?_ e he hz
    have hm : y.val ∉ f '' closure Sᶜ := by rintro ⟨x,_,hx⟩; exact miss y hy ⟨x,hx⟩
    exact mem_of_superset ((hc.image ho.continuous).isClosed.isOpen_compl.mem_nhds hm)
      (compl_subset_compl.mpr (image_mono subset_closure))
  exact one_end_closure hi (one_end_dense pi single) pi single hj hk hf

open ForceBallField

omit [CompactSpace N] [T2Space N] [TopologicalSpace N] in
theorem genusZero_sheet_closure (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (N : Type) [TopologicalSpace N] [CompactSpace N] [T2Space N] (M : Set ExteriorAmbient) (sub : retainedSheets A τ d ⊆ M)
        (k : ↥M → N), IsEmbedding k → (range k)ᶜ.Finite →
        ∀ i : Fin 2, sheetPatch ↥(closure (range (fun x : verticalSheets A τ d i =>
          k ⟨verticalFamily A τ d ⟨i,x⟩,
            sub ((verticalFamily_range A τ d).subset (mem_range_self _))⟩))) := by
  filter_upwards [genusZero_filled_sheets b,genusZero_vertical_embedding b,genusZero_proper_cuts b,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d h hv hp he hd hd1 A τ N _ _ _ M sub k hk hf i
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  have sep := he _ le_rfl A (fun i => Fin.elim0 i)
  have hS : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hc.1 hc.2 A _ _
      (hp.2 i _ (baseAway_closed hc.1 hc.2 A _) sep).1
  let j : ↥(verticalSheets A τ d i) → ↥M := fun x => ⟨verticalFamily A τ d ⟨i,x⟩,
    sub ((verticalFamily_range A τ d).subset (mem_range_self _))⟩
  have hj : IsClosedEmbedding j := IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (hv.comp (IsClosedEmbedding.sigmaMk (σ := fun l => ↥(verticalSheets A τ d l)) (i := i)))
  let := cylinderFilledTopology (Real.artanh (realizationCriticalParameter d))
  obtain ⟨e,_⟩ := filledCut_closure hS (verticalDomain_cocompact hc.1 hc.2 A
    (Real.sqrt_pos.mpr (genusZeroWaist_pos b d)) _) hj hk hf
  exact sheetPatch.homeomorph e (h i)

end SteklovLean.Realization.Finite.BridgeScale
