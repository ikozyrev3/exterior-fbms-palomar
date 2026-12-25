module

public import SteklovLean.Realization.Finite.ArticleWideRim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Relative openness of the remaining side of a boundary cut. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def outsideBand (ρ : ℝ) : Set Plane :=
  {y | 0 ≤ y.1 ∧ 4*ρ ≤ physicalRadiusFlatDisplacement y ∧ physicalRadiusFlatDisplacement y < 9*ρ/2}

theorem outsideBand_wide {ρ : ℝ} : outsideBand ρ ⊆ wideHalfAnnulus ρ := by
  intro y hy
  obtain ⟨hl,hu⟩ := physicalRadiusFlatDisplacement_norm_bounds y
  exact ⟨hy.1,by linarith [hy.2.1],by linarith [hy.2.2]⟩

def wideAtlas.outside (h : wideAtlas A τ d r) (ht : 0 < τ) (hs : separateShells A τ)
    (i : Fin 2) (j : V) (y : outsideBand (Real.sqrt τ)) : ↥(verticalSheets A τ d i) :=
  ⟨h.source i j y,(h.source_retained ht hs i j (outsideBand_wide y.property)).mpr y.property.2.1⟩

theorem collarCoord_continuousAt {θ : Real.Angle} {x : ExteriorAmbient}
    (hn : rimFrame c θ x + sphereChartXAxis ≠ 0) : ContinuousAt (collarCoord c θ) x := by
  have ci := (sphereChartInverse_contDiffAt_of_not_southPole _ hn).continuousAt
  have cu := ci.comp (f := rimFrame c θ) (rimFrame c θ).continuous.continuousAt
  have ca := articleAnnulusVerticalCoordinates_contDiff.continuous.continuousAt.comp cu
  exact continuous_fst.continuousAt.comp ca

set_option maxHeartbeats 400000 in
theorem wideAtlas.outside_open (h : wideAtlas A τ d r) (ht : 0 < τ) (hs : separateShells A τ)
    (hc : 0 < c) (hc1 : c < 1) (i : Fin 2) (j : V)
    (hf : ContinuousOn (outerSheet c (doublingSheets τ d A i)) (verticalSheets A τ d i))
    (loc : ∀ q ∈ verticalSheets A τ d i,
      centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
      q ∈ collarPatch A τ r (A.boundaryAngle j) ∧
      0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1) :
    IsOpenEmbedding (h.outside ht hs i j) := by
  let f := h.outside ht hs i j
  let θ := A.boundaryAngle j
  let Z := (verticalSheets A τ d i).domRestrict (outerSheet c (doublingSheets τ d A i))
  let g := collarCoord c θ ∘ Z
  have hg (y) : g (f y) = y.val := (h.source_spec i j (outsideBand_wide y.property)).2.2.2
  have cf : Continuous f :=
    (((h.source_lipschitz i j).continuousOn.mono outsideBand_wide).domRestrict).subtype_mk _
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨cf,fun x y e => Subtype.ext ((hg x).symm.trans ((congrArg g e).trans (hg y))),?_⟩
  intro S hS
  obtain ⟨T,hT,hST⟩ := isOpen_induced_iff.mp hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  have hw := outsideBand_wide y.property
  have hn := h.frame_ne i j ht hw
  have cz : Continuous Z := hf.domRestrict
  have cg : ContinuousAt g (f y) :=
    (collarCoord_continuousAt (c := c) (θ := θ) (x := Z (f y)) hn).comp (f := Z) cz.continuousAt
  have cd : Continuous (fun x : ↥(verticalSheets A τ d i) =>
      centreDistance (boundaryCylinderPoint c θ) x.val) :=
    (centreDistance_continuous hc hc1 _).comp continuous_subtype_val
  have hd := (h.source_spec i j hw).2.2.1.trans_lt
    (show 15*Real.sqrt τ < 16*Real.sqrt τ by linarith [Real.sqrt_pos.mpr ht])
  have hT' : g (f y) ∈ T := by rw [hg]; exact (show y ∈ Subtype.val ⁻¹' T by rwa [hST])
  have hr : physicalRadiusFlatDisplacement (g (f y)) < 9*Real.sqrt τ/2 := by
    rw [hg]; exact y.property.2.2
  have cn : Continuous (fun x => rimFrame c θ (Z x) + sphereChartXAxis) :=
    ((rimFrame c θ).continuous.comp cz).add continuous_const
  have hn' : rimFrame c θ (Z (f y)) + sphereChartXAxis ≠ 0 := hn
  filter_upwards [cd.continuousAt.eventually (gt_mem_nhds hd),cg (hT.mem_nhds hT'),
    (physicalRadiusFlatDisplacement_continuous.continuousAt.comp cg).eventually
      (gt_mem_nhds hr),cn.continuousAt.eventually (eventually_ne_nhds hn')] with x hx hxT hxR ne
  obtain ⟨hp,hx0⟩ := loc _ x.property hx
  have lo : 4*Real.sqrt τ ≤ physicalRadiusFlatDisplacement (g x) := by
    have test := (mem_iInter.mp x.property.2 (.inr j)).resolve_left (not_le.mpr hx)
    change halfCutTest _ (rimFrame c θ (Z x)) at test
    rw [halfCutTest_iff ne] at test
    apply (sq_le_sq₀ (by positivity) (physicalRadiusFlatDisplacement_nonneg _)).mp
    rw [physicalRadiusFlatDisplacement_sq]
    exact test
  let z : outsideBand (Real.sqrt τ) := ⟨g x,hx0,lo,hxR⟩
  refine ⟨z,by rw [← hST]; exact hxT,Subtype.ext ?_⟩
  obtain ⟨hq,_,_,eq⟩ := h.source_spec i j (outsideBand_wide z.property)
  exact h.1.injOn i _ hq hp eq

end SteklovLean.Realization.Finite.BridgeScale
