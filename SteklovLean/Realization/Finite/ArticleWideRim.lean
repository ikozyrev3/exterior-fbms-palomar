module

public import SteklovLean.Realization.Finite.ArticleCollarGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The sheet inverse on both sides of the attaching semicircle. -/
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

def wideAtlas (A : FiniteDoublingData c U V) (τ d r : ℝ) :=
  collarLower A τ d r ∧ wideCollarCovers A τ d r

namespace wideAtlas
variable (h : wideAtlas A τ d r) (i : Fin 2) (j : V)

def source (y : Plane) : HalfCylinder (Real.artanh c) := by
  classical
  exact if hy : y ∈ wideHalfAnnulus (Real.sqrt τ) then (h.2 i j y hy).choose
    else boundaryCylinderPoint c (A.boundaryAngle j)

theorem source_spec {y : Plane} (hy : y ∈ wideHalfAnnulus (Real.sqrt τ)) :
    let θ := A.boundaryAngle j
    let q := h.source i j y
    q ∈ collarPatch A τ r θ ∧ ‖collarLift θ q‖ ≤ 10*Real.sqrt τ ∧
      centreDistance (boundaryCylinderPoint c θ) q ≤ 15*Real.sqrt τ ∧
      collarCoord c θ (outerSheet c (doublingSheets τ d A i) q) = y := by
  simp only [source,dite_eq_left hy]
  exact (h.2 i j y hy).choose_spec

theorem source_lipschitz : LipschitzOnWith 8 (h.source i j) (wideHalfAnnulus (Real.sqrt τ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨hp,_,_,ep⟩ := h.source_spec i j hy
  obtain ⟨hq,_,_,eq⟩ := h.source_spec i j hx
  have hl := h.1 i _ _ hp _ hq
  rw [ep,eq] at hl
  refine (collar_dist _ _).trans ?_
  rw [dist_eq_norm]
  norm_num
  linarith

def sheet (y : Plane) := outerSheet c (doublingSheets τ d A i) (h.source i j y)

theorem frame_ne (ht : 0 < τ) {y : Plane} (hy : y ∈ wideHalfAnnulus (Real.sqrt τ)) :
    rimFrame c (A.boundaryAngle j) (h.sheet i j y) + sphereChartXAxis ≠ 0 := by
  intro he
  have hp := (h.source_spec i j hy).2.2.2
  change collarCoord c (A.boundaryAngle j) (h.sheet i j y) = y at hp
  simp [collarCoord,sphereChartInverse,he,articleAnnulusVerticalCoordinates] at hp
  have hn := hy.2.1
  rw [← hp,show ((0,0):Plane) = 0 by rfl,norm_zero] at hn
  linarith [Real.sqrt_pos.mpr ht]

theorem agree {s : ℝ} (a : collarAtlas A τ d s) {y : Plane} (hy : y ∈ halfAnnulus (Real.sqrt τ)) :
    h.source i j y = a.source i j y := by
  obtain ⟨hp,_,_,ep⟩ := h.source_spec i j (halfAnnulus_subset_wide (Real.sqrt_nonneg _) hy)
  obtain ⟨hq,_,eq⟩ := a.source_spec i j hy
  rcases le_total r s with hrs | hsr
  · exact a.1.injOn i _ ⟨hp.1,hp.2.trans_le hrs⟩ hq (ep.trans eq.symm)
  exact h.1.injOn i _ hp ⟨hq.1,hq.2.trans_le hsr⟩ (ep.trans eq.symm)

end wideAtlas

theorem wideAtlas.source_retained (h : wideAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (i : Fin 2) (j : V) {y : Plane} (hy : y ∈ wideHalfAnnulus (Real.sqrt τ)) :
    h.source i j y ∈ verticalSheets A τ d i ↔ 4*Real.sqrt τ ≤ physicalRadiusFlatDisplacement y := by
  let q := h.source i j y
  let X := rimFrame c (A.boundaryAngle j) (h.sheet i j y)
  obtain ⟨hp,_,hq,he⟩ := h.source_spec i j hy
  have hu : centreDistance (seamPole A (.inr j)) q < 16*Real.sqrt τ :=
    hq.trans_lt (by linarith [Real.sqrt_pos.mpr ht])
  have htest : verticalCutTest A (Real.sqrt τ) (.inr j) (h.sheet i j y) ↔
      4*Real.sqrt τ ≤ physicalRadiusFlatDisplacement y := by
    change halfCutTest (Real.sqrt τ) X ↔ _
    rw [halfCutTest_iff (h.frame_ne i j ht hy)]
    have e : physicalRadiusFlatDisplacement y ^ 2 =
        (sphereChartInverse X).ofLp 0 ^ 2 + (sphereChartInverse X).ofLp 1 ^ 2 := by
      rw [physicalRadiusFlatDisplacement_sq]
      change ((sphereChartInverse X).ofLp 0,(sphereChartInverse X).ofLp 1) = y at he
      exact congrArg (fun z : Plane => z.1^2 + z.2^2) he.symm
    rw [← e,sq_le_sq₀ (by positivity) (physicalRadiusFlatDisplacement_nonneg _)]

  constructor
  · intro H
    exact htest.mp ((mem_iInter.mp H.2 (.inr j)).resolve_left hu.not_ge)
  · intro H
    refine ⟨hp.1.1,mem_iInter.mpr fun k => ?_⟩
    by_cases e : Sum.inr j = k
    · subst k
      exact Or.inr (htest.mpr H)
    · left
      change 16*Real.sqrt τ ≤ centreDistance (seamPole A k) q
      exact le_of_not_gt fun hk => disjoint_left.mp (hs e) hu.le hk.le

theorem window_wideAtlas {G : ℝ} (hg : 0 < G) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ → wideAtlas A τ d r := by
  obtain ⟨r,hr,L⟩ := window_collarLower (U := U) (V := V) hg
  obtain ⟨δ,hδ,H⟩ := wideCollarCovers_of_small (U := U) (V := V) hr
  refine ⟨r,hr,?_⟩
  filter_upwards [L,baseAway_separated (U := U) (V := V) hg,waist_eventually_small hg hδ,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d l b hs hd hd1 u hu τ A ha hw hb hsep
  change 0 < d at hd
  refine ⟨l u hu A ha hw hb,H hd hd1.le (finiteDoublingWaistScale_pos u d)
    (hs u hu) A hsep hb ?_⟩
  intro i q hq
  have ht : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    rw [realizationCriticalHeight]
    linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  have h := hw q ht (b u hu A ha q hq.1)
  unfold doublingSheets
  split <;> simpa only [abs_neg,one_mul] using h

theorem matched_wideAtlas (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        wideAtlas A τ d r := by
  obtain ⟨r,hr,H⟩ := window_wideAtlas (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b))
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  refine ⟨r,hr,?_⟩
  filter_upwards [H,W 1 1 one_pos one_pos,matched_collarBound γ b (half_pos one_pos),matched_rimIncidence γ b]
    with d h w e m F hF
  obtain ⟨z,hz,heq,_,_,hw,hv,ha⟩ := w F hF
  obtain ⟨u,hu,_,hb⟩ := e F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  subst u
  obtain ⟨v,hv',_,hi⟩ := m F hF
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst v
  exact ⟨z,hz,heq,h _ hv _ ha hw hb hi.1⟩

theorem genusZero_wideAtlas (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      wideAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r := by
  obtain ⟨r,hr,H⟩ := window_wideAtlas (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b)
  refine ⟨r,hr,?_⟩
  filter_upwards [H,genusZero_window_height b one_pos one_pos,
    genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b] with d h w e m
  exact h _ le_rfl _ (fun k => Fin.elim0 k) w.2.2 e m.1

end SteklovLean.Realization.Finite.BridgeScale
