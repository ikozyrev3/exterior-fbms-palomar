module

public import SteklovLean.Realization.Finite.ArticleFilledRim
public import SteklovLean.Realization.Finite.ArticleSheetFilling
public import SteklovLean.Realization.Finite.CompactBoundaryAttachment
public import SteklovLean.Realization.Finite.ConnectedFiniteFillingCaps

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

open scoped Manifold
variable {J : Type} {M : Set ExteriorAmbient}

theorem filledOriginal_dense (p : J → OpenPartialHomeomorph (↥M) ℂ)
    (R : J → ℝ) (hr : ∀ j, 0 < R j) :
    letI := fillingTopology p R
    DenseRange (ofOriginal : ↥M → Filling (M := ↥M) (J := J)) := by
  let := fillingTopology p R
  rintro (x|j)
  · exact subset_closure (mem_range_self x)
  rw [mem_closure_iff]
  intro U ho hu
  have op := ho.preimage (continuous_filledChartInverse p R hr j)
  have op' := Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ op
  have ne : (Subtype.val '' (filledDiskMap p R j ⁻¹' U)).Nonempty := by
    refine ⟨0,⟨0,Metric.mem_ball_self (hr j)⟩,?_,rfl⟩
    simpa [filledDiskMap,filledChartInverse,puncture] using hu
  obtain ⟨_,⟨z,hz,rfl⟩,hn⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ op' ne
  refine ⟨filledDiskMap p R j z,hz,(p j).symm z.val,?_⟩
  exact (filledChartInverse_of_ne p j (show z.val ≠ 0 from hn)).symm

def sheetCaps (M : Set ExteriorAmbient) (J : Type) (b : ℕ) :=
  ∃ (p : J → OpenPartialHomeomorph (↥M) ℂ) (R : ℝ), 0 < R ∧
    (∀ i, (p i).target = Metric.ball (0 : ℂ) R \ {0}) ∧
    (Pairwise fun i j => Disjoint (p i).source (p j).source) ∧
    letI := fillingTopology p (fun _ => R)
    let N := Filling (M := ↥M) (J := J)
    CompactSpace N ∧ T2Space N ∧ ConnectedSpace N ∧
    IsOpenEmbedding (ofOriginal : ↥M → N) ∧ DenseRange (ofOriginal : ↥M → N) ∧
    hasRimAtlas (fun z => z ∈ filledRim M J) ∧
    Nat.card (ConnectedComponents ↥(filledRim M J)) = b ∧
    ∃ B : BoundaryCircleParametrization N b (filledRim M J),
      CompactSpace (FiniteBoundaryCap B) ∧ T2Space (FiniteBoundaryCap B) ∧
      ConnectedSpace (FiniteBoundaryCap B)

theorem sheetPunctures.caps [Fintype J] {b : ℕ} (h : sheetPunctures M J)
    (hc : IsConnected M) (ha : hasRimAtlas (fun x : ↥M => ‖x.val‖ = 1))
    (he : Nonempty ((Fin b × Circle) ≃ₜ ↥(M ∩ {X | ‖X‖ = 1}))) :
    sheetCaps M J b := by
  obtain ⟨p,R,hr,ht,hd,hx,hi,hk⟩ := h
  let r := fun _ : J => R
  have hs : ∀ i, 0 < r i := fun _ => hr
  let := fillingTopology p r
  let N := Filling (M := ↥M) (J := J)
  let _ : ConnectedSpace ↥M := isConnected_iff_connectedSpace.mp hc
  let _ : CompactSpace N := compactSpaceFilling_of_isCompact_truncatedCore p r
    (fun _ => R/2) hs (fun _ => (half_pos hr).le) (fun _ => half_lt_self hr) ht (hk _ (half_pos hr))
  let _ : T2Space N := t2Space_filling p r hs ht (fun ne => hd ne) hi
  let _ : ConnectedSpace N := filling_connectedSpace p r hs
  obtain ⟨B⟩ := filledRim_parametrization p r hs he.some
  refine ⟨p,R,hr,ht,hd,inferInstanceAs (CompactSpace N),inferInstanceAs (T2Space N),
    inferInstanceAs (ConnectedSpace N),isOpenEmbedding_ofOriginal p r hs ht,
    filledOriginal_dense p r hs,filledRim_atlas p r hs ht hd hx ha,boundary_component_count B,
    B,finiteCap_compact B,?_,finiteCap_connectedSpace B⟩
  exact BoundaryAttachment.hausdorff B.map (finiteCapBoundary b) B.injective
    (finiteCapBoundary_injective b) B.continuous (finiteCapBoundary_continuous b)

end SteklovLean.Realization.Finite.BridgeScale
