module

public import SteklovLean.Realization.Finite.ArticleCapGlued
public import SteklovLean.Realization.Finite.CapFiniteHomology
public import SteklovLean.Realization.Finite.CompactBoundaryAttachment
public import SteklovLean.Realization.Finite.FiniteCapOpenDisks
public import SteklovLean.Realization.Finite.FiniteCappingInterior

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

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

open FraserSargentHalfCylinderCharts

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def capPlaneAt (x : X) := ∃ e : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ e.source

theorem capPlaneAt.of_embeddings {f : Y → X} (hf : IsOpenEmbedding f)
    {g : Y → ℝ × ℝ} (hg : IsOpenEmbedding g) (p : Y) : capPlaneAt (f p) := by
  let : Nonempty Y := ⟨p⟩
  let u := hf.toOpenPartialHomeomorph f
  let v := hg.toOpenPartialHomeomorph g
  refine ⟨u.symm.trans v,⟨?_,?_⟩⟩
  · change f p ∈ u.target
    rw [show u.target = range f from hf.toOpenPartialHomeomorph_target f]
    exact mem_range_self _
  change u.symm (f p) ∈ v.source
  rw [show v.source = univ from hg.toOpenPartialHomeomorph_source g]
  trivial

theorem capPositive_open {g : Y → Ici (0:ℝ) × ℝ} (hg : IsOpenEmbedding g)
    (h : ∀ y, 0 < (g y).1.val) :
    IsOpenEmbedding ((Prod.map Subtype.val id : Ici (0:ℝ) × ℝ → ℝ × ℝ) ∘ g) := by
  let f : Ici (0:ℝ) × ℝ → ℝ × ℝ := Prod.map Subtype.val id
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  refine ⟨hf.comp hg.isEmbedding,?_⟩
  obtain ⟨s,hs,es⟩ := hf.isInducing.isOpen_iff.mp hg.isOpen_range
  have eq : range (f ∘ g) = s ∩ {p | 0 < p.1} := by
    ext p
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨show g y ∈ f ⁻¹' s from es.symm ▸ mem_range_self _,h y⟩
    rintro ⟨hp,ht⟩
    change 0 < p.1 at ht
    have hm : (⟨p.1,ht.le⟩,p.2) ∈ f ⁻¹' s := hp
    rw [es] at hm
    obtain ⟨y,ey⟩ := hm
    exact ⟨y,congrArg f ey⟩
  rw [eq]
  exact hs.inter (isOpen_lt continuous_const continuous_fst)

variable {N : Type} [TopologicalSpace N] [T2Space N] {D : Set N} {b : ℕ}

theorem finiteCap_plane_original (B : BoundaryCircleParametrization N b D)
    {x : N} (he : rimChartAt (fun y => y ∈ D) x) : capPlaneAt (finiteCapOriginal B x) := by
  by_cases hx : x ∈ D
  · obtain ⟨V,hV,u,hu,p,ep⟩ := finiteCap_seam B hx he
    rw [← ep]
    exact capPlaneAt.of_embeddings hu
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap hV.isOpenEmbedding_subtypeVal) p
  obtain ⟨e,ex,mark⟩ := he
  have hd : IsClosed D := B.range_eq ▸ (isCompact_range B.continuous).isClosed
  let W := e.source ∩ Dᶜ
  have hw : IsOpen W := e.open_source.inter hd.isOpen_compl
  have hi := (finiteCapInterior_isOpenEmbedding B).comp
    (IsOpenEmbedding.inclusion (show W ⊆ Dᶜ from inter_subset_right)
      (hw.preimage continuous_subtype_val))
  have hg := (halfSpaceCoordinates 0).isOpenEmbedding.comp (e.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion (show W ⊆ e.source from inter_subset_left)
      (hw.preimage continuous_subtype_val)))
  refine capPlaneAt.of_embeddings hi (capPositive_open hg ?_) ⟨x,ex,hx⟩
  intro y
  change 0 < 0 + (e y.val).val 0
  rw [zero_add]
  exact lt_of_le_of_ne (e y.val).property (Ne.symm (mt (mark _ y.property.1).mp y.property.2))

theorem finiteCap_plane_atlas (B : BoundaryCircleParametrization N b D)
    (ha : hasRimAtlas (fun y => y ∈ D)) : Nonempty (ChartedSpace (ℝ × ℝ) (FiniteBoundaryCap B)) := by
  obtain ⟨a,_,_,mark⟩ := ha
  have h (p : FiniteBoundaryCap B) : capPlaneAt p := by
    by_cases hp : p ∈ range (finiteCapOriginal B)
    · obtain ⟨x,rfl⟩ := hp
      exact finiteCap_plane_original B ⟨chartAt (EuclideanHalfSpace 2) x,mem_chart_source _ x,
        mark _ (chart_mem_atlas _ x)⟩
    have hm : p ∈ range (finiteCapOpenDisks B) := by rw [finiteCapOpenDisks_range]; exact hp
    obtain ⟨⟨i,z⟩,rfl⟩ := hm
    exact capPlaneAt.of_embeddings (finiteCapOpenDisk_isOpenEmbedding B i)
      (Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp
        Metric.isOpen_ball.isOpenEmbedding_subtypeVal) z
  unfold capPlaneAt at h
  choose e he using h
  exact ⟨⟨range e,e,he,fun x => mem_range_self x⟩⟩

open scoped Cardinal

theorem finiteCap_rim_rank [CompactSpace N] [ConnectedSpace N]
    (B : BoundaryCircleParametrization N b D) (ha : hasRimAtlas (fun y => y ∈ D)) :
    firstRationalRank (FiniteBoundaryCap B) < ℵ₀ := by
  obtain ⟨a⟩ := finiteCap_plane_atlas B ha
  let _ := finiteCap_compact B
  let _ := finiteCap_connectedSpace B
  let _ : T2Space (FiniteBoundaryCap B) := BoundaryAttachment.hausdorff B.map
    (finiteCapBoundary b) B.injective (finiteCapBoundary_injective b) B.continuous
    (finiteCapBoundary_continuous b)
  let _ := ChartedSpace.secondCountable_of_sigmaCompact (ℝ × ℝ) (FiniteBoundaryCap B)
  exact CartesianCap.surface_rank_lt_aleph0 _

end SteklovLean.Realization.Finite.BridgeScale
