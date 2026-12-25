module

public import SteklovLean.FinitePunctureHalfSpaceCharts
public import SteklovLean.Realization.Finite.ArticleHalfSpaceAtlas
public import SteklovLean.Realization.Finite.FiniteBoundaryCapping

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff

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

open FinitePunctureHalfSpaceCharts
open scoped Manifold
variable {J : Type} {M : Set ExteriorAmbient}

def filledRim (M : Set ExteriorAmbient) (J : Type) : Set (Filling (M := ↥M) (J := J)) :=
  ofOriginal '' {x : ↥M | ‖x.val‖ = 1}

theorem filledRim_atlas (p : J → OpenPartialHomeomorph (↥M) ℂ) (R : J → ℝ)
    (hr : ∀ j, 0 < R j)
    (ht : ∀ i, (p i).target = Metric.ball (0 : ℂ) (R i) \ {0})
    (hd : Pairwise fun i j => Disjoint (p i).source (p j).source)
    (he : ∀ i, ∀ x ∈ (p i).source, 1 < ‖x.val‖)
    (ha : hasRimAtlas (fun x : ↥M => ‖x.val‖ = 1)) :
    letI := fillingTopology p R
    hasRimAtlas (fun z => z ∈ filledRim M J) := by
  let := fillingTopology p R
  obtain ⟨a,_,_,h⟩ := ha
  apply hasRimAtlas_of_cover
  rintro (x|j)
  · have hy : rimChartAt (fun x : ↥M => ‖x.val‖ = 1) x :=
      ⟨chartAt (EuclideanHalfSpace 2) x,mem_chart_source _ x,h _ (chart_mem_atlas _ x)⟩
    apply hy.push (isOpenEmbedding_ofOriginal p R hr ht)
    intro z
    exact ⟨fun hz => ⟨z,hz,rfl⟩,by rintro ⟨w,hw,e⟩; exact ofOriginal_injective e ▸ hw⟩
  let e := halfSpaceFilledChart p R hr ht (fun ne => hd ne) j
  refine ⟨e,puncture_mem_halfSpaceFilledChart_source p R hr ht (fun ne => hd ne) j,?_⟩
  intro z hz
  have pos := halfSpaceFilledChart_target_subset_modelInterior p R hr ht (fun ne => hd ne) j (e.map_source hz)
  change (e z).val ∈ interior (range (𝓡∂ 2)) at pos
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at pos
  have hn : z ∉ filledRim M J := by
    change z ∈ (halfSpaceFilledChart p R hr ht (fun ne => hd ne) j).source at hz
    rw [halfSpaceFilledChart_source,filledChart_source,range_filledDiskMap_eq p R hr ht] at hz
    rintro ⟨x,hx,rfl⟩
    rcases hz with hz|⟨y,hy,eq⟩
    · change (Sum.inl x : ↥M ⊕ J) = Sum.inr j at hz
      cases hz
    obtain rfl := ofOriginal_injective eq
    exact (he j _ hy).ne' hx
  exact iff_of_false (ne_of_gt pos) hn

theorem filledRim_parametrization {b : ℕ} (p : J → OpenPartialHomeomorph (↥M) ℂ)
    (R : J → ℝ) (hr : ∀ j, 0 < R j)
    (e : (Fin b × Circle) ≃ₜ ↥(M ∩ {X | ‖X‖ = 1})) :
    letI := fillingTopology p R
    Nonempty (BoundaryCircleParametrization (Filling (M := ↥M) (J := J)) b (filledRim M J)) := by
  let := fillingTopology p R
  let f (x : Fin b × Circle) : ↥M := ⟨(e x).val,(e x).property.1⟩
  have hf : Continuous f := (continuous_subtype_val.comp e.continuous).subtype_mk _
  refine ⟨⟨ofOriginal ∘ f,(continuous_ofOriginal p R hr).comp hf,?_,?_⟩⟩
  · intro x y h
    have eq : f x = f y := ofOriginal_injective h
    have ev := congrArg Subtype.val eq
    exact e.injective (Subtype.ext ev)
  rw [range_comp]
  apply congrArg (ofOriginal '' ·)
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (e y).property.2
  intro hx
  obtain ⟨y,eq⟩ := e.surjective ⟨x.val,x.property,hx⟩
  have ev := congrArg Subtype.val eq
  exact ⟨y,Subtype.ext ev⟩

end SteklovLean.Realization.Finite.BridgeScale
