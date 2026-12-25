module

public import SteklovLean.Realization.Finite.DoublingSheetSetting
public import SteklovLean.Realization.Finite.FullSheetSection

@[expose] public section

/-!
# The points of the sheets of a doubling near the centres

A point of a sheet below the ends is cleared, so that `doubling_sheet_window` applies to it, or its horizontal radius at
some centre is at most `41/10 √τ`, and then the estimate at the bridge of this centre applies.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
variable {U V : Type} [Fintype U] [Fintype V]

/-- The radius in the chart of a half centre is almost bounded by the distance to the centre. -/
theorem half_radius_upper {W : ExteriorAmbient} (h : ‖W-sphereChartXAxis‖ ≤ 1/8) :
    flatRadius (chartPlane W) ≤ 16/15*‖W-sphereChartXAxis‖ := by
  let D := ‖W-sphereChartXAxis‖
  let N := ‖W+sphereChartXAxis‖
  have hD : 0 ≤ D := norm_nonneg _
  change D ≤ 1/8 at h
  have two : ‖(2:ℝ) • sphereChartXAxis‖ = 2 := by
    rw [norm_smul]
    simp [sphereChartXAxis]
  have e1 : W+sphereChartXAxis = (2:ℝ) • sphereChartXAxis + (W-sphereChartXAxis) := by
    rw [two_smul]
    abel
  have n1 : 15/8 ≤ N := by
    have h1 := norm_sub_le_norm_add ((2:ℝ) • sphereChartXAxis) (W-sphereChartXAxis)
    rw [← e1,two] at h1
    change 2-D ≤ N at h1
    linarith
  have hne : W+sphereChartXAxis ≠ 0 := norm_pos_iff.mp (by change 0 < N; linarith)
  have hN : 0 < N^2 := by positivity
  have m1 : (15/8)^2 ≤ N^2 := by gcongr
  have r1 := chartPlane_radius_sq W
  rw [sphereChartInverse_norm_sq_distance W hne] at r1
  change _ + _ = 4*D^2/N^2 at r1
  have hr : 0 ≤ flatRadius (chartPlane W) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hr (by positivity)).mp
  change _ ≤ (16/15*D)^2
  have h2 : 4*D^2/N^2 ≤ (16/15*D)^2 := by
    rw [div_le_iff₀ hN]
    linarith [mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ (16/15*D)^2)]
  refine le_trans ?_ h2
  rw [← r1]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [Fintype U] [Fintype V] in
/-- The horizontal radius at a centre is almost bounded by the distance to the centre. -/
theorem centreRadius_upper {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (A : FiniteDoublingData c U V) (e : U ⊕ V)
    {X : ExteriorAmbient} (hX : ‖X-centrePoint A e‖ ≤ 1/8) : centreRadius A e X ≤ 16/15*‖X-centrePoint A e‖ := by
  cases e with
  | inl k =>
    have h := fullHorizontal_pythagoras hc hc1 (A.fullPole k).val X
    have h₁ : fullHorizontalRadius (A.fullPole k).val X ≤ ‖X-annulusCylinderPosition c (A.fullPole k).val‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [← h]; exact le_add_of_nonneg_right (sq_nonneg _))
    exact h₁.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
  | inr j =>
    have e₂ := (halfFrame_height hc hc1 (A.boundaryAngle j) X).2
    change _ = ‖X-centrePoint A (.inr j)‖ at e₂
    have h := half_radius_upper (W := (halfFrame c (A.boundaryAngle j)).symm X) (by rw [e₂]; exact hX)
    rw [e₂] at h
    exact h

/-- Outside the balls of radius `16√τ` the horizontal radius is at least `5√τ`. -/
theorem doublingSetting.radius_lower {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}
    (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c) (hρ : 0 < Real.sqrt τ)
    (hρ1 : Real.sqrt τ ≤ 1/10000000) (i : Fin 2) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ baseAway A (Real.sqrt τ))
    (low : (q.1 : ℝ) ≤ realizationCriticalHeight d+3) (e : U ⊕ V)
    (h₁ : 16*Real.sqrt τ ≤ centreDistance (seamPole A e) q) (h₂ : centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ) :
    5*Real.sqrt τ ≤ centreRadius A e (outerSheet c (doublingSheets τ d A i) q) := by
  let X := outerSheet c (doublingSheets τ d A i) q
  have sh : ‖X-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 := H.shift i q hq low
  have D := abs_le.mp (H.distance i hq low e)
  change _ ≤ ‖X-_‖-_ ∧ ‖X-_‖-_ ≤ _ at D
  cases e with
  | inl k =>
    let p := (A.fullPole k).val
    change 16*Real.sqrt τ ≤ centreDistance p q at h₁
    change centreDistance p q ≤ 40*Real.sqrt τ at h₂
    have s₁ := short_chord_radius hc hc1 hn p q (by linarith)
    have s₂ := fullHorizontalRadius_lipschitz p (annulusCylinderPosition c q) X
    rw [norm_sub_rev] at s₂
    change _ ≤ fullHorizontalRadius p X
    linarith
  | inr j =>
    let p := boundaryCylinderPoint c (A.boundaryAngle j)
    let W := (halfFrame c (A.boundaryAngle j)).symm X
    change 16*Real.sqrt τ ≤ centreDistance p q at h₁
    change centreDistance p q ≤ 40*Real.sqrt τ at h₂
    change _ ≤ ‖X-annulusCylinderPosition c p‖-centreDistance p q ∧
      ‖X-annulusCylinderPosition c p‖-centreDistance p q ≤ _ at D
    obtain ⟨e₁,e₂⟩ := halfFrame_height hc hc1 (A.boundaryAngle j) X
    have hN : ‖articleAnnulusCylinderNormal c p‖ = 1 := by
      have := articleAnnulusCylinderNormal_unit c p
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [norm_nonneg (articleAnnulusCylinderNormal c p)]
    have quad : |inner ℝ (X-annulusCylinderPosition c p) (articleAnnulusCylinderNormal c p)| ≤ Real.sqrt τ := by
      have q₁ := chord_normal_quadratic hc hc1 hn p q (by linarith)
      have q₂ := abs_real_inner_le_norm (X-annulusCylinderPosition c q) (articleAnnulusCylinderNormal c p)
      rw [hN,mul_one] at q₂
      have q₃ : X-annulusCylinderPosition c p = (X-annulusCylinderPosition c q)+
          (annulusCylinderPosition c q-annulusCylinderPosition c p) := by abel
      rw [q₃,inner_add_left]
      refine (abs_add_le _ _).trans ?_
      have q₄ : centreDistance p q^2 ≤ (40*Real.sqrt τ)^2 := pow_le_pow_left₀ dist_nonneg h₂ 2
      have q₅ : Real.sqrt τ*Real.sqrt τ ≤ 1/10000000*Real.sqrt τ := mul_le_mul_of_nonneg_right hρ1 hρ.le
      linarith
    obtain ⟨c₁,_⟩ := half_radius_comparison (W := W)
      (by rw [show ‖W-sphereChartXAxis‖ = _ from e₂]; change ‖X-annulusCylinderPosition c p‖ ≤ _; linarith)
      (by
        rw [show W.ofLp 2 = _ from e₁,show ‖W-sphereChartXAxis‖ = _ from e₂]
        refine quad.trans ?_
        change _ ≤ ‖X-annulusCylinderPosition c p‖/2
        linarith)
    rw [show ‖W-sphereChartXAxis‖ = _ from e₂] at c₁
    change ‖X-annulusCylinderPosition c p‖/2 ≤ centreRadius A (.inr j) X at c₁
    change _ ≤ centreRadius A (.inr j) X
    linarith

/-- **The two kinds of points of the sheets below the ends.** -/
theorem doublingSetting.sheet_cases {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}
    (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c) (hρ : 0 < Real.sqrt τ)
    (hρ1 : Real.sqrt τ ≤ 1/10000000) (i : Fin 2) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ baseAway A (Real.sqrt τ))
    (low : (q.1 : ℝ) ≤ realizationCriticalHeight d+3) :
    doublingCleared A τ d i 2 (41/10) q ∨ ∃ e, centreDistance (seamPole A e) q < 16*Real.sqrt τ ∧
      centreRadius A e (outerSheet c (doublingSheets τ d A i) q) ≤ 41/10*Real.sqrt τ := by
  by_contra! h
  obtain ⟨n,h⟩ := h
  refine n fun e => ?_
  rcases lt_or_ge (centreDistance (seamPole A e) q) (16*Real.sqrt τ) with h₁ | h₁
  · have h₂ := h e h₁
    have D := (abs_le.mp (H.distance i hq low e)).2
    have h₃ := centreRadius_upper hc hc1 A e (X := outerSheet c (doublingSheets τ d A i) q) (by linarith)
    exact ⟨by linarith,fun _ => h₂.le⟩
  · exact ⟨by linarith,fun h₂ => by linarith [H.radius_lower hc hc1 hn hρ hρ1 i hq low e h₁ h₂]⟩

end SteklovLean.Realization.Finite.StackOuter
