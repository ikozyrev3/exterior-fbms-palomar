module

public import Batteries.Tactic.OpenPrivate
public import SteklovLean.Realization.Embedding.SeamDense
public import SteklovLean.Realization.Finite.DoublingEnds
public import SteklovLean.Realization.Finite.DoublingSeamMap
public import SteklovLean.Realization.Finite.DoublingSheetCases

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The retained sheets of a doubling near the seams: a retained point near a centre lies outside the seam cylinder,
and the points around which the whole sheet is retained are dense. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev E := ExteriorAmbient
variable {U V : Type} [Fintype U] [Fintype V]

omit [Fintype U] [Fintype V] in
/-- The converse of `cutTest_of_radius`. -/
theorem radius_of_cutTest {c : ℝ} {A : FiniteDoublingData c U V} (hc : 0 < c) (hc1 : c < 1) {ρ : ℝ} (e : U ⊕ V)
    {X : E} (hX : ‖X-centrePoint A e‖ ≤ 1) (h : verticalCutTest A ρ e X) : 4*ρ ≤ centreRadius A e X := by
  cases e with
  | inl k => exact h
  | inr j =>
    let Y := (halfFrame c (A.boundaryAngle j)).symm X
    change halfCutTest ρ Y at h
    have near : ‖Y-sphereChartXAxis‖ ≤ 1 := by
      rw [(halfFrame_height hc hc1 (A.boundaryAngle j) X).2]
      exact hX
    have ne : Y+sphereChartXAxis ≠ 0 := by
      intro e
      have h₁ : Y-sphereChartXAxis = (-2:ℝ) • sphereChartXAxis := by
        rw [eq_neg_of_add_eq_zero_left e]
        module
      have h₂ : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
      rw [h₁,norm_smul,h₂] at near
      norm_num at near
    exact Real.le_sqrt_of_sq_le ((halfCutTest_iff ne).mp h)

/-- **A retained point near a centre lies outside the seam cylinder.** -/
theorem vertical_outside {c τ d : ℝ} {A : FiniteDoublingData c U V} (N : nearCentres A τ d) (hc : 0 < c) (hc1 : c < 1)
    (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/1000000) {i : Fin 2} {q : HalfCylinder (Real.artanh c)}
    (hq : q ∈ verticalSheets A τ d i) (e : U ⊕ V)
    (near : ‖outerSheet c (doublingSheets τ d A i) q-centrePoint A e‖ ≤ 31/2*Real.sqrt τ) :
    4*Real.sqrt τ ≤ centreRadius A e (outerSheet c (doublingSheets τ d A i) q) := by
  obtain ⟨n₁,n₂⟩ := N i q hq e
  have n₂ := n₂ ((n₁ (by linarith)).2.1.trans (by norm_num))
  have cd : centreDistance (seamPole A e) q < 16*Real.sqrt τ := by
    rw [centreDistance_norm]
    have h := norm_sub_le_norm_sub_add_norm_sub (annulusCylinderPosition c q)
      (outerSheet c (doublingSheets τ d A i) q) (centrePoint A e)
    rw [norm_sub_rev (annulusCylinderPosition c q) (outerSheet c (doublingSheets τ d A i) q)] at h
    linarith
  rcases mem_iInter.mp hq.2 e with h | h
  · exact absurd h (not_le.mpr cd)
  · exact radius_of_cutTest hc hc1 e (by linarith) h

/-- The seams have charts whose domains contain with a point the outer part of its ray. -/
def raySeams {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set E) : Prop :=
  ∀ e, ∀ i : Fin 2, ∃ dom κ g F, seamChart A τ d P e i dom κ g F ∧ ∀ y ∈ dom, ∀ t : ℝ, 1 ≤ t → t • y ∈ dom

/-- **The points around which the whole sheet is retained are dense in the retained sheet.** -/
theorem vertical_dense {d τ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V} {P : U ⊕ V → Set E}
    (H : doublingSetting A τ d P) (N : nearCentres A τ d)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hn : 1/4 ≤ neckScale (realizationCriticalParameter d)) (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/10000000)
    (far : ∀ e f, e ≠ f → 100*Real.sqrt τ ≤ ‖centrePoint A e-centrePoint A f‖) (seam : raySeams A τ d P) {i : Fin 2}
    {q : HalfCylinder (Real.artanh (realizationCriticalParameter d))} (hq : q ∈ verticalSheets A τ d i) :
    q ∈ closure {q | verticalSheets A τ d i ∈ 𝓝 q} := by
  let c := realizationCriticalParameter d
  let S := outerSheet c (doublingSheets τ d A i)
  set ρ := Real.sqrt τ with eρ
  rcases le_total (realizationCriticalHeight d+2) (q.1 : ℝ) with top | top
  · exact subset_closure (H.end_nhds N hc hc1 hn (by linarith) i top).1
  have big {q : HalfCylinder (Real.artanh c)} (hq : q ∈ baseAway A ρ) (low : (q.1 : ℝ) ≤ realizationCriticalHeight d+3)
      (e) (h : centreDistance (seamPole A e) q ≤ 40*ρ) (h' : 4*ρ < centreRadius A e (S q)) :
      ρ < centreDistance (seamPole A e) q := by
    have h₁ := (abs_le.mp (H.distance i hq low e)).2
    change ‖S q-_‖-_ ≤ ρ/4 at h₁
    have h₂ := centreRadius_upper hc hc1 A e (X := S q) (by linarith)
    linarith
  by_cases all : ∀ e, centreDistance (seamPole A e) q ≤ 40*ρ → 4*ρ < centreRadius A e (S q)
  · refine subset_closure (H.nhds_of_gt hc hc1 hρ (by linarith) (fun e => ⟨?_,all e⟩) (by linarith)).1
    rcases le_or_gt (centreDistance (seamPole A e) q) (40*ρ) with h | h
    · exact big hq.1 (by linarith) e h (all e h)
    · change ρ < _
      linarith
  push Not at all
  obtain ⟨e,h₁,h₂⟩ := all
  have h₃ : centreDistance (seamPole A e) q < 16*ρ := by
    by_contra! h
    have : 5*ρ ≤ centreRadius A e (S q) := H.radius_lower hc hc1 hn hρ hρ1 i hq.1 (by linarith) e h h₁
    linarith
  obtain ⟨dom,κ,g,F,T,ray⟩ := seam e i
  obtain ⟨m,eq⟩ := T.unique q hq h₃ (by rw [T.radius]; change centreRadius A e (S q) ≤ _; linarith)
  set y := κ (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q)
  have r : flatRadius y = 4*ρ := le_antisymm (by rw [T.radius]; exact h₂) m.2.1
  have ev : ∀ᶠ t in 𝓝[>] (1:ℝ), t • y ∈ domRing dom (4*ρ) (9/2*ρ) ∧ 4*ρ < flatRadius (t • y) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (show (1:ℝ) < 9/8 by norm_num))] with t t₁ t₂
    change 1 < t at t₁
    have e := flatRadius_smul (by linarith : (0:ℝ) ≤ t) y
    rw [r] at e
    have b₁ : 1*(4*ρ) < t*(4*ρ) := mul_lt_mul_of_pos_right t₁ (by linarith)
    have b₂ : t*(4*ρ) ≤ 9/8*(4*ρ) := mul_le_mul_of_nonneg_right t₂.le (by linarith)
    exact ⟨⟨ray y m.1 t t₁.le,by rw [e]; linarith,by rw [e]; linarith⟩,by rw [e]; linarith⟩
  have lim : Tendsto (fun t : ℝ => t • y) (𝓝[>] 1) (𝓝[domRing dom (4*ρ) (9/2*ρ)] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,ev.mono fun _ h => h.1⟩
    have : Tendsto (fun t : ℝ => t • y) (𝓝 1) (𝓝 ((1:ℝ) • y)) := (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim' := (T.cont y m).tendsto.comp lim
  rw [← eq] at lim'
  refine mem_closure_of_tendsto lim' (ev.mono fun t h => ?_)
  obtain ⟨hy,hr⟩ := h
  set q' := g (t • y)
  have hq' : q' ∈ verticalSheets A τ d i := T.mem _ hy
  have cl : centreDistance (seamPole A e) q' < 16*ρ := T.close _ hy
  have rad : 4*ρ < centreRadius A e (S q') := by
    rw [← T.radius]
    change 4*ρ < flatRadius (κ (outerSheet _ _ (g (t • y))))
    rwa [T.coord _ hy]
  have low : (q'.1 : ℝ) ≤ realizationCriticalHeight d+2 := by
    have h₁ := ambient_chord_lower hn (seamPole A e) q'
    have h₂ : |((seamPole A e).1 : ℝ)-q'.1| ≤ cylinderPoleChordSeparation (seamPole A e) q' := by
      rw [abs_sub_comm]; exact le_add_of_nonneg_right (norm_nonneg _)
    change _ ≤ 8*centreDistance _ q' at h₁
    linarith [(abs_le.mp (h₂.trans h₁)).1,H.top e]
  have rads (f) (h : centreDistance (seamPole A f) q' ≤ 40*ρ) : 4*ρ < centreRadius A f (S q') := by
    by_cases hf : f = e
    · subst hf; exact rad
    exfalso
    have h₁ := far e f (Ne.symm hf)
    rw [centreDistance_norm] at h cl
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (centrePoint A e) (annulusCylinderPosition c q') (centrePoint A f)
    rw [norm_sub_rev (centrePoint A e) (annulusCylinderPosition c q')] at h₂
    linarith
  refine (H.nhds_of_gt hc hc1 hρ (by linarith) (fun f => ⟨?_,rads f⟩) (by linarith)).1
  rcases le_or_gt (centreDistance (seamPole A f) q') (40*ρ) with h | h
  · exact big hq'.1 (by linarith) f h (rads f h)
  · change ρ < _
    linarith

end SteklovLean.Realization.Embedding
