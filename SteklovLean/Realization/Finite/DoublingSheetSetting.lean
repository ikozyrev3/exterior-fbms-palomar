module

public import SteklovLean.Realization.Finite.DoublingScaleLipschitz

@[expose] public section

/-!
# The surface near the points of the outer sheets of a doubling

`doublingSetting` collects the geometric facts about the retained sheets and the bridges which enter the
estimate of the source on the sheets. Outside the seams at the horizontal radius `4ρ`, `ρ = √τ`, a sheet is
a neighbourhood of its points in the surface.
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

/-- The surface of a doubling: the retained sheets and the bridges `P`. -/
def doublingSurface {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient) :
    Set ExteriorAmbient := retainedSheets A τ d ∪ ⋃ e, P e

/-- The geometric facts about the sheets and the bridges of a doubling. -/
structure doublingSetting {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ)
    (P : U ⊕ V → Set ExteriorAmbient) : Prop where
  family : IsClosedEmbedding (verticalFamily A τ d)
  patch_closed : ∀ e, IsClosed (P e)
  patch_disjoint : Pairwise fun e f => Disjoint (P e) (P f)
  contact : ∀ e, ∀ X ∈ retainedSheets A τ d, X ∈ P e →
    centreRadius A e X = 4*Real.sqrt τ ∧ ‖X-centrePoint A e‖ ≤ 16*Real.sqrt τ
  shift : ∀ i, ∀ q ∈ baseAway A (Real.sqrt τ), (q.1 : ℝ) ≤ realizationCriticalHeight d+3 →
    ‖outerSheet c (doublingSheets τ d A i) q-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4
  cont : ∀ i, ContinuousOn (outerSheet c (doublingSheets τ d A i)) (baseAway A (Real.sqrt τ))
  top : ∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1

/-- The point is at distance at least `kρ` from the centres, and near a centre its horizontal radius in the
chart of the bridge is at least `Λρ`. -/
def doublingCleared {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) (k Λ : ℝ)
    (q : HalfCylinder (Real.artanh c)) : Prop :=
  ∀ e, k*Real.sqrt τ ≤ centreDistance (seamPole A e) q ∧
    (centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ →
      Λ*Real.sqrt τ ≤ centreRadius A e (outerSheet c (doublingSheets τ d A i) q))

variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- The cut of the bridges is at the horizontal radius `4ρ`. -/
theorem cutTest_of_radius (hc : 0 < c) (hc1 : c < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (e : U ⊕ V) {X : ExteriorAmbient}
    (hX : ‖X-centrePoint A e‖ ≤ 1) (h : 4*ρ ≤ centreRadius A e X) : verticalCutTest A ρ e X := by
  cases e with
  | inl k => exact h
  | inr j =>
    let Y := (halfFrame c (A.boundaryAngle j)).symm X
    change halfCutTest ρ Y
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
    refine (halfCutTest_iff ne).mpr ?_
    have h₃ := pow_le_pow_left₀ (by positivity) h 2
    refine h₃.trans (le_of_eq ?_)
    change Real.sqrt _^2 = _
    rw [Real.sq_sqrt]
    · rfl
    · change 0 ≤ (sphereChartInverse Y).ofLp 0^2+(sphereChartInverse Y).ofLp 1^2
      positivity

theorem centreDistance_norm (A : FiniteDoublingData c U V) (e : U ⊕ V) (q : HalfCylinder (Real.artanh c)) :
    centreDistance (seamPole A e) q = ‖annulusCylinderPosition c q-centrePoint A e‖ := by
  rw [← dist_eq_norm,dist_comm]
  rfl

/-- Distance to a centre in space and on the annulus. -/
theorem doublingSetting.distance (H : doublingSetting A τ d P) (i : Fin 2) {q : HalfCylinder (Real.artanh c)}
    (hq : q ∈ baseAway A (Real.sqrt τ)) (low : (q.1 : ℝ) ≤ realizationCriticalHeight d+3) (e : U ⊕ V) :
    |‖outerSheet c (doublingSheets τ d A i) q-centrePoint A e‖-centreDistance (seamPole A e) q| ≤
      Real.sqrt τ/4 := by
  rw [centreDistance_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact H.shift i q hq low

theorem doublingSetting.base (_H : doublingSetting A τ d P) {i : Fin 2} {k Λ : ℝ} (hk : 1 ≤ k)
    {q : HalfCylinder (Real.artanh c)} (h : doublingCleared A τ d i k Λ q) : q ∈ baseAway A (Real.sqrt τ) :=
  fun e => (le_mul_of_one_le_left (Real.sqrt_nonneg _) hk).trans (h e).1

/-- A point which is cleared with radius `4ρ` is retained. -/
theorem doublingSetting.mem (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1)
    (hρ1 : Real.sqrt τ ≤ 1/120) {i : Fin 2} {q : HalfCylinder (Real.artanh c)}
    (hq : q ∈ baseAway A (Real.sqrt τ)) (low : (q.1 : ℝ) ≤ realizationCriticalHeight d+3)
    (h : ∀ e, centreDistance (seamPole A e) q ≤ 16*Real.sqrt τ →
      4*Real.sqrt τ ≤ centreRadius A e (outerSheet c (doublingSheets τ d A i) q)) :
    q ∈ verticalSheets A τ d i := by
  refine ⟨hq,mem_iInter.mpr fun e => ?_⟩
  by_cases he : 16*Real.sqrt τ ≤ centreDistance (seamPole A e) q
  · exact .inl he
  · have h' := (not_le.mp he).le
    refine .inr (cutTest_of_radius hc hc1 (Real.sqrt_nonneg _) e ?_ (h e h'))
    linarith [(abs_le.mp (H.distance i hq low e)).2]

/-- A retained point that is not on a bridge has the sheet as a neighbourhood in the surface. -/
theorem doublingSetting.surface_nhds (H : doublingSetting A τ d P) {i : Fin 2}
    {q : HalfCylinder (Real.artanh c)} (hq : q ∈ verticalSheets A τ d i)
    (far : ∀ e, 16*Real.sqrt τ < ‖outerSheet c (doublingSheets τ d A i) q-centrePoint A e‖ ∨
      4*Real.sqrt τ < centreRadius A e (outerSheet c (doublingSheets τ d A i) q)) :
    outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i ∈
      𝓝[doublingSurface A τ d P] (outerSheet c (doublingSheets τ d A i) q) := by
  let B : Fin 2 ⊕ (U ⊕ V) → Set ExteriorAmbient :=
    Sum.elim (fun i => outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i) P
  have ei := fun i => sheet_closedEmbedding H.family i
  have hB : ∀ k, IsClosed (B k) := by
    rintro (k | e)
    · have h := (ei k).isClosed_range
      rwa [range_domRestrict] at h
    · exact H.patch_closed e
  refine piece_nhds (A := B) hB (k := .inl i) ?_ ?_
  · rintro X (hX | hX)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hX
      exact mem_iUnion.mpr ⟨.inl k,hk⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp hX
      exact mem_iUnion.mpr ⟨.inr e,he⟩
  · rintro (k | e) hne hX
    · obtain ⟨p,hp,ep⟩ := hX
      have h := H.family.injective (show verticalFamily A τ d ⟨k,⟨p,hp⟩⟩ =
        verticalFamily A τ d ⟨i,⟨q,hq⟩⟩ from ep)
      exact hne (congrArg Sum.inl (congrArg Sigma.fst h))
    · obtain ⟨h₁,h₂⟩ := H.contact e _ (mem_iUnion.mpr ⟨i,q,hq,rfl⟩) hX
      exact (far e).elim (fun h => absurd h₂ (not_le.mpr h)) fun h => h.ne' h₁

/-- Points strictly outside the seams are interior points of the retained sheet and of the sheet in the surface. -/
theorem doublingSetting.nhds_of_gt (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < Real.sqrt τ)
    (hρ1 : Real.sqrt τ ≤ 1/1000) {i : Fin 2} {q : HalfCylinder (Real.artanh c)}
    (h : ∀ e, Real.sqrt τ < centreDistance (seamPole A e) q ∧ (centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ →
      4*Real.sqrt τ < centreRadius A e (outerSheet c (doublingSheets τ d A i) q)))
    (low : (q.1 : ℝ) < realizationCriticalHeight d+3) :
    verticalSheets A τ d i ∈ 𝓝 q ∧
      outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i ∈
        𝓝[doublingSurface A τ d P] (outerSheet c (doublingSheets τ d A i) q) := by
  set ρ := Real.sqrt τ with eρ
  let E := outerSheet c (doublingSheets τ d A i)
  have hb : q ∈ baseAway A ρ := fun e => (h e).1.le
  have mem : q ∈ verticalSheets A τ d i := H.mem hc hc1 (hρ1.trans (by norm_num)) hb low.le fun e he =>
    ((h e).2 (by linarith)).le
  have cont (e) : ContinuousAt (centreDistance (seamPole A e)) q :=
    (centreDistance_continuous hc hc1 (seamPole A e)).continuousAt
  constructor
  · have base : ∀ᶠ z in 𝓝 q, z ∈ baseAway A ρ :=
      eventually_all.mpr fun e => ((cont e).eventually_const_lt (h e).1).mono fun _ hz => hz.le
    have cs : ContinuousAt E q := (H.cont i).continuousAt base
    have lw : ∀ᶠ z in 𝓝 q, (z.1 : ℝ) < realizationCriticalHeight d+3 :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (gt_mem_nhds low)
    have ev : ∀ᶠ z in 𝓝 q, ∀ e, centreDistance (seamPole A e) z ≤ 16*ρ → 4*ρ ≤ centreRadius A e (E z) := by
      refine eventually_all.mpr fun e => ?_
      by_cases hj : centreDistance (seamPole A e) q ≤ 40*ρ
      · obtain ⟨L,hL,lip⟩ := centreRadius_lipschitz (U := U) (V := V)
        have h₁ : 4*ρ < centreRadius A e (E q) := (h e).2 hj
        have h₂ : ‖E q-centrePoint A e‖-_ ≤ ρ/4 := (abs_le.mp (H.distance i hb low.le e)).2
        have c₁ : Tendsto (fun z => ‖E z-E q‖) (𝓝 q) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp cs
        let η := min (centreRadius A e (E q)-4*ρ) ρ
        have hη : 0 < η := lt_min (by linarith) hρ
        have η₁ : η ≤ centreRadius A e (E q)-4*ρ := min_le_left _ _
        have η₂ : η ≤ ρ := min_le_right _ _
        have p₁ : 0 < η/(L+1) := by positivity
        filter_upwards [c₁.eventually_lt_const p₁] with z hz _
        have b : (L+1)*‖E z-E q‖ ≤ η := by
          have := mul_le_mul_of_nonneg_left hz.le (by linarith : 0 ≤ L+1)
          have e : (L+1)*(η/(L+1)) = η := by field_simp
          rwa [e] at this
        have n0 := norm_nonneg (E z-E q)
        have n1 := mul_nonneg hL n0
        have t := norm_sub_le_norm_sub_add_norm_sub (E z) (E q) (centrePoint A e)
        have l := (abs_le.mp (lip hc hc1 A e (E z) (E q) (by linarith) (by linarith)).2).1
        linarith
      · filter_upwards [(cont e).eventually_const_lt (lt_of_le_of_lt (by linarith) (not_le.mp hj) :
          16*ρ < _)] with z hz hz'
        exact absurd hz' (not_le.mpr hz)
    filter_upwards [base,lw,ev] with z h₁ h₂ h₃ using H.mem hc hc1 (hρ1.trans (by norm_num)) h₁ h₂.le h₃
  · refine H.surface_nhds mem fun e => ?_
    have h₂ := (abs_le.mp (H.distance i hb low.le e)).1
    by_cases hj : centreDistance (seamPole A e) q ≤ 40*ρ
    · exact .inr ((h e).2 hj)
    · exact .inl (by
        change 16*ρ < _
        linarith [not_le.mp hj])

/-- The same at the points cleared from the seams. -/
theorem doublingSetting.nhds (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < Real.sqrt τ)
    (hρ1 : Real.sqrt τ ≤ 1/1000) {i : Fin 2} {q : HalfCylinder (Real.artanh c)}
    (h : doublingCleared A τ d i (3/2) (81/20) q) (low : (q.1 : ℝ) < realizationCriticalHeight d+3) :
    verticalSheets A τ d i ∈ 𝓝 q ∧
      outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i ∈
        𝓝[doublingSurface A τ d P] (outerSheet c (doublingSheets τ d A i) q) :=
  H.nhds_of_gt hc hc1 hρ hρ1 (fun e => ⟨lt_of_lt_of_le (by linarith) (h e).1,
    fun he => lt_of_lt_of_le (by linarith) ((h e).2 he)⟩) low

end SteklovLean.Realization.Finite.StackOuter
