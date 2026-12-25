module

public import SteklovLean.Realization.Finite.ArticleCollarCoverage
public import SteklovLean.Realization.Finite.ArticlePregluingGraphPatch
public import SteklovLean.Realization.Finite.ArticleRimHeight

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Inverting the retained projection and recovering the actual vertical graph. -/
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

theorem collar_dist (p q : HalfCylinder (Real.artanh c)) :
    dist q p ≤ collarMetric p q := by
  let t := Real.Angle.toReal (q.2-p.2)
  have ht : (t : AddCircle (2*Real.pi)) = q.2-p.2 := Real.Angle.coe_toReal _
  have hb : |t| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hn : ‖(t : AddCircle (2*Real.pi))‖ = |t| :=
    (AddCircle.norm_coe_eq_abs_iff (p := 2*Real.pi) Real.two_pi_pos.ne').2
      (by rw [abs_of_pos Real.two_pi_pos]; linarith)
  rw [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,dist_eq_norm,← ht,hn]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

namespace collarAtlas
variable (h : collarAtlas A τ d r) (i : Fin 2) (j : V)

def source (y : Plane) : HalfCylinder (Real.artanh c) := by
  classical
  exact if hy : y ∈ halfAnnulus (Real.sqrt τ) then (h.2 i j y hy).choose
    else boundaryCylinderPoint c (A.boundaryAngle j)

theorem source_spec {y : Plane} (hy : y ∈ halfAnnulus (Real.sqrt τ)) :
    let θ := A.boundaryAngle j
    let q := h.source i j y
    q ∈ collarPatch A τ r θ ∧ centreDistance (boundaryCylinderPoint c θ) q ≤ 15*Real.sqrt τ ∧
      collarCoord c θ (outerSheet c (doublingSheets τ d A i) q) = y := by
  simp only [source,dite_eq_left hy]
  exact (h.2 i j y hy).choose_spec

theorem source_lipschitz : LipschitzOnWith 8 (h.source i j) (halfAnnulus (Real.sqrt τ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨hp,_,ep⟩ := h.source_spec i j hy
  obtain ⟨hq,_,eq⟩ := h.source_spec i j hx
  have hl := h.1 i _ _ hp _ hq
  rw [ep,eq] at hl
  refine (collar_dist _ _).trans ?_
  rw [dist_eq_norm]
  norm_num
  linarith

def sheet (y : Plane) := outerSheet c (doublingSheets τ d A i) (h.source i j y)

def height (y : Plane) := rimHeight c (A.boundaryAngle j) (h.sheet i j y)

theorem frame_ne (ht : 0 < τ) {y : Plane} (hy : y ∈ halfAnnulus (Real.sqrt τ)) :
    rimFrame c (A.boundaryAngle j) (h.sheet i j y) + sphereChartXAxis ≠ 0 := by
  intro he
  have hp := (h.source_spec i j hy).2.2
  change collarCoord c (A.boundaryAngle j) (h.sheet i j y) = y at hp
  simp [collarCoord,sphereChartInverse,he,articleAnnulusVerticalCoordinates] at hp
  have hn := (halfAnnulus_norm hy).1
  rw [← hp,show ((0,0):Plane) = 0 by rfl,norm_zero] at hn
  linarith [Real.sqrt_pos.mpr ht]

theorem graph_eq (ht : 0 < τ) {y : Plane} (hy : y ∈ halfAnnulus (Real.sqrt τ)) :
    sphereChart (articlePregluingVerticalGraphPoint (h.height i j) y) =
      rimFrame c (A.boundaryAngle j) (h.sheet i j y) := by
  let X := rimFrame c (A.boundaryAngle j) (h.sheet i j y)
  have hp := (h.source_spec i j hy).2.2
  change ((sphereChartInverse X).ofLp 0,(sphereChartInverse X).ofLp 1) = y at hp
  refine Eq.trans (congrArg sphereChart ?_) (sphereChart_rightInverse X (h.frame_ne i j ht hy))
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  have h₃ : h.height i j y = (sphereChartInverse X).ofLp 2 := rfl
  ext k
  fin_cases k <;> simp [articlePregluingVerticalGraphPoint,h₃] <;> first | exact h₁.symm | exact h₂.symm

theorem continuous_sheet
    (hf : ContinuousOn (outerSheet c (doublingSheets τ d A i)) (baseAway A (Real.sqrt τ))) :
    ContinuousOn (h.sheet i j) (halfAnnulus (Real.sqrt τ)) :=
  hf.comp (h.source_lipschitz i j).continuousOn (fun _ hy => (h.source_spec i j hy).1.1.1)

theorem continuous_height (ht : 0 < τ)
    (hf : ContinuousOn (outerSheet c (doublingSheets τ d A i)) (baseAway A (Real.sqrt τ))) :
    ContinuousOn (h.height i j) (halfAnnulus (Real.sqrt τ)) := by
  intro y hy
  have hc := (rimFrame c (A.boundaryAngle j)).continuous.continuousAt.comp_continuousWithinAt
    (h.continuous_sheet i j hf y hy)
  have hi := (sphereChartInverse_contDiffAt_of_not_southPole _ (h.frame_ne i j ht hy)).continuousAt
  have hu := hi.comp_continuousWithinAt (f := (rimFrame c (A.boundaryAngle j)) ∘ h.sheet i j) hc
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp_continuousWithinAt
    (f := sphereChartInverse ∘ (rimFrame c (A.boundaryAngle j)) ∘ h.sheet i j) hu

end collarAtlas

def collarGraphs (A : FiniteDoublingData c U V) (τ d r η : ℝ) :=
  ∃ h : collarAtlas A τ d r, ∀ i j,
    ContinuousOn (h.sheet i j) (halfAnnulus (Real.sqrt τ)) ∧
    ContinuousOn (h.height i j) (halfAnnulus (Real.sqrt τ)) ∧
    ∀ y ∈ halfAnnulus (Real.sqrt τ), |h.height i j y| ≤ η*Real.sqrt τ ∧
      sphereChart (articlePregluingVerticalGraphPoint (h.height i j) y) =
        rimFrame c (A.boundaryAngle j) (h.sheet i j y)

theorem window_collarGraphs {G η : ℝ} (hg : 0 < G) (hη : 0 < η) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      Real.sqrt τ ≤ δ → smallWindow d τ κ A → properCutPair τ d A →
      ∀ r, collarAtlas A τ d r → collarGraphs A τ d r η := by
  obtain ⟨δ,κ,hδ,hκ,H⟩ := small_graph_rimHeight hη
  refine ⟨δ,κ,hδ,hκ,?_⟩
  filter_upwards [baseAway_separated (U := U) (V := V) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d b hd hd1 u hu τ A ha hs hw hp r h
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hsep := b u hu A ha
  refine ⟨h,fun i j => ?_⟩
  have hf := (hp i _ (baseAway_closed hc.1 hc.2 A _) hsep).1
  refine ⟨h.continuous_sheet i j hf,h.continuous_height i j ht hf,fun y hy =>
    ⟨?_,h.graph_eq i j ht hy⟩⟩
  let q := h.source i j y
  obtain ⟨hq,hb,_⟩ := h.source_spec i j hy
  have htime : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    rw [realizationCriticalHeight]
    linarith [hq.1.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  apply H hd hd1 (Real.sqrt_pos.mpr ht) hs (A.boundaryAngle j) q (doublingSheets τ d A i)
  · exact hb.trans (by linarith [Real.sqrt_pos.mpr ht])
  · have ha' := hw q htime (hsep q hq.1.1)
    unfold doublingSheets
    split <;> simpa only [abs_neg] using ha'


end SteklovLean.Realization.Finite.BridgeScale
