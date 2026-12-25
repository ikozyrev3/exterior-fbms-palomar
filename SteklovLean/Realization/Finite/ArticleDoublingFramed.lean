module

public import SteklovLean.Realization.Finite.ArticleSheetGraphRegular
public import SteklovLean.Realization.Finite.ArticleWideRim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The two sheets of the doubling over the interpolation half annulus of a half
bridge are framed graphs with an almost conformal base map. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The linear part of the frame of a half bridge of the doubling. -/
def halfFrame (c : ℝ) (θ : Real.Angle) : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  (articleHalfRecenteringQTransposeLinearIsometryEquiv
    (articleAnnulusBoundaryChartDisplacement c) 0).symm.trans
      (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ.toReal : Real.Angle))

theorem halfFrame_apply (c : ℝ) (θ : Real.Angle) (X : ExteriorAmbient) :
    articleAnnulusHalfCenterFrame c θ.toReal 0 X = halfFrame c θ X := rfl

theorem halfFrame_symm (c : ℝ) (θ : Real.Angle) (Z : ExteriorAmbient) :
    rimFrame c θ Z = (halfFrame c θ).symm Z := rfl

theorem window_framed {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) →
      ∀ {r s : ℝ} (_ : wideAtlas A τ d s) (a : collarAtlas A τ d r) (i : Fin 2) (j : V),
        framedGraph (A.boundaryAngle j)
          (halfFrame (realizationCriticalParameter d) (A.boundaryAngle j)) (Real.sqrt τ)
          (doublingSheets τ d A i) (a.source i j) (a.height i j) := by
  obtain ⟨ε,hε,H⟩ := uniform_collarChart_error (m := 1/4) (by norm_num) (by norm_num)
  filter_upwards [baseAway_separated (U := U) (V := V) hg,
    waist_eventually_small hg (show 0 < min (ε/20) (1/20) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d b hs hd hd1 u hu τ A ha hw hb r s w a i j
  change 0 < d at hd
  let c := realizationCriticalParameter d
  let θ := A.boundaryAngle j
  let ρ := Real.sqrt τ
  let f := doublingSheets τ d A i
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨s1,s2⟩ := le_min_iff.mp (hs u hu)
  change ρ ≤ _ at s1 s2
  have lift (y : Plane) (hy : y ∈ halfAnnulus ρ) : ‖collarLift θ (a.source i j y)‖ ≤ 10*ρ := by
    rw [← w.agree i j a hy]
    exact (w.source_spec i j (halfAnnulus_subset_wide hρ.le hy)).2.1
  have ht' (y : Plane) (hy : y ∈ halfAnnulus ρ) : |f (a.source i j y)| ≤ ρ := by
    have hq := (a.source_spec i j hy).1.1
    have h1 : ((a.source i j y).1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      rw [realizationCriticalHeight]
      linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
    have h := hw _ h1 (b u hu A ha _ hq.1)
    unfold f doublingSheets
    split <;> simpa only [abs_neg,one_mul] using h
  refine ⟨a.source_lipschitz i j,fun y hy => (lift y hy).trans (by linarith),?_,?_,?_⟩
  · intro x hx y hy
    let p := a.source i j x
    let q := a.source i j y
    have small (z : Plane) (hz : z ∈ halfAnnulus ρ) :
        ‖(collarLift θ (a.source i j z),f (a.source i j z))‖ < ε := by
      rw [Prod.norm_def]
      refine max_lt ((lift z hz).trans_lt (by linarith)) ?_
      rw [Real.norm_eq_abs]
      exact (ht' z hz).trans_lt (by linarith)
    have h := H hd hd1.le θ (collarLift θ p,f p) (collarLift θ q,f q) (small x hx) (small y hy)
    dsimp only at h
    rw [collarChart_graph,collarChart_graph] at h
    have ex : collarCoord c θ (outerSheet c f p) = x := (a.source_spec i j hx).2.2
    have ey : collarCoord c θ (outerSheet c f q) = y := (a.source_spec i j hy).2.2
    change ‖collarCoord c θ (outerSheet c f q) - collarCoord c θ (outerSheet c f p) -
      c • (collarLift θ q - collarLift θ p)‖ ≤ _ at h
    rw [ex,ey] at h
    have hm := collarLift_difference θ p q ((lift x hx).trans_lt (by linarith))
      ((lift y hy).trans_lt (by linarith))
    have hh : |f q - f p| ≤ ‖collarLift θ q - collarLift θ p‖ :=
      (hb i _ (a.source_spec i j hx).1.1 _ (a.source_spec i j hy).1.1).trans (by linarith)
    have hn : ‖(collarLift θ q,f q) - (collarLift θ p,f p)‖ = ‖collarLift θ q - collarLift θ p‖ := by
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_eq_left hh]
    rw [hn] at h
    refine h.trans (le_of_eq ?_)
    norm_num
    rfl
  · intro y hy
    exact (a.source_spec i j hy).2.2
  · intro y hy
    have h := a.graph_eq i j ht hy
    change chartGraph _ y = (halfFrame c θ).symm (outerSheet c f (a.source i j y)) at h
    rw [h,LinearIsometryEquiv.apply_symm_apply]

end SteklovLean.Realization.Finite.BridgeScale
