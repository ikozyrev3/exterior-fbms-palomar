module

public import SteklovLean.Realization.Analytic.MovedCharts
public import SteklovLean.Realization.Analytic.SheetContinuity
public import SteklovLean.Realization.Analytic.SheetEndForce

@[expose] public section

/-! **lem:continuity: the operators of the sheets of the doubling depend continuously on the force**, on the sheet of the force `0`. -/
noncomputable section
open scoped Topology ContDiff NNReal
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open Jets Collar Neck
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Away from the discs the glued chart is the outer sheet. -/
theorem gluedChart_outside {J : Type} {R : ℝ} {t θ l : J → ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient} {q : ℝ × ℝ} (h : ∀ j, 37 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) :
    gluedChart R t θ l O Z q = O q := by
  unfold gluedChart pickDisc
  exact dif_neg fun ⟨j, hj⟩ => (h j).not_gt hj

/-- **Continuity of the operators of the sheets of the doubling in the force.** Let `Y F` be a chart of the glued sheet `r` for every force `F` of the ball. On the sheet of the force `0` the operators and conormals of the
charts `Y F ∘ moveMap_F` converge, in the norms of the patches with the weight `exp (-δ t)`, to those of `Y F₀ ∘ moveMap_{F₀}` as `F → F₀` in the ball. -/
theorem doubling_sheet_continuity (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let u := realizationCriticalParameter d
    let R := 5 / 2 * Real.sqrt (referenceWaist γ b d)
    ∃ (hu : 0 < u) (hu1 : u < 1), ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 →
      let τ := sheetTau (β := b) (matchedHeights (referenceData γ b d z₀))
      let c := mixAngle (matchedFullAngles (referenceData γ b d z₀)) (matchedHalfAngles (referenceData γ b d z₀))
      ForceMoves γ b d ρ τ c → ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient),
        (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C F (Y F)) → ∀ w : ℝ × ℝ → ℝ, (∀ p, w p ≤ 1) →
          let X := fun F q => Y F (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) q)
          ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ F in 𝓝[closedBall 0 (d ^ 2)] F₀,
            SheetChartComparison α δ (Real.artanh u) τ c (fun j => R / annulusRadius u (τ j)) (annulusRadius u) w K ε (X F₀) (X F) := by
  obtain ⟨ε', hε', seam⟩ := (matched_doublingFamily γ b).seam
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [doubling_moved_sheet_local_chart γ b hC hρ hρ1, doubling_sheet_end_uniform γ b hα hα1 hδ hδ1, forceShift_continuousOn γ b, referenceLift_continuousOn γ b, seam, win,
    waist_eventually gp (root_log_small (show (0 : ℝ) < 1 / 100 by norm_num)), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d loc fin cs cl seam win small hd hd1
  change 0 < d at hd
  intro u R
  obtain ⟨hu, hu1, loc⟩ := loc
  refine ⟨hu, hu1, fun z₀ hz₀ => ?_⟩
  intro τ c mv F₀ hF₀ r Y hY w hw X
  have R0 : 0 < R := mul_pos (by norm_num) (Real.sqrt_pos.mpr (referenceWaist_pos (γ := γ) (b := b) d))
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have Rs : 37 / 20 * R ≤ 1 / 2 := by
    obtain ⟨z, hz, -⟩ := hY F₀ hF₀
    have h : Real.sqrt (referenceWaist γ b d) ≤ 1 / 100 := (small _ (win F₀ hF₀' z hz).1).1
    simp only [R]; linarith
  -- the heights of the centres
  have top (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F) (j) :
      sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j ≤ realizationCriticalHeight d + 1 := by
    rw [(matched_marks _).height j]
    exact (seam _ _ ⟨⟨F, z, mem_closedBall_zero_iff.mp hF, hz, rfl⟩, rfl⟩).1 _
  have hT0 (t : ℝ) (h : realizationCriticalHeight d + 2 ≤ t) (j) (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (z : AdmissibleCriticalDoublingCoordinates γ b d)
      (hz : z.val = input γ b (branchRadius γ b) d F) (θ θ' : ℝ) : 1 ≤ holeDist (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j) θ' (t, θ) := by
    have h1 := abs_sub_le_holeDist (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j) θ' (t, θ)
    have h2 := le_abs_self (t - sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j)
    have h3 := top F hF z hz j
    change |t - _| ≤ _ at h1
    linarith
  -- at the end the charts are those of the outer sheet
  have outer (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) : ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F ∧
      ∀ q : ℝ × ℝ, realizationCriticalHeight d + 2 ≤ q.1 → X F q = doublingOuter d (referenceWaist γ b d) (referenceData γ b d z) (sideSheet (endSign r)) q := by
    obtain ⟨z, hz, r₃, h, a, α, K, K', B, gap, P, v, ZF, ZH, dF, dH, gF, gH, e⟩ := hY F hF
    refine ⟨z, hz, fun q hq => ?_⟩
    have m : moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) q = q :=
      moveMap_far hρ _ _ fun j => (by linarith : 2 * ρ ≤ 1).trans (hT0 q.1 hq j 0 (mem_closedBall_zero_iff.mpr h0) z₀ hz₀ q.2 (c j))
    change Y F (moveMap _ _ _ _ _ q) = _
    rw [m, e]
    refine gluedChart_outside fun j => ?_
    have h1 := hT0 q.1 hq j F hF z hz q.2 (mixAngle (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z)) j)
    have h2 : 1 / 2 ≤ annulusRadius u (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j) :=
      Jets.radius_half (realizationCriticalParameter_ge_half hd1.le) hu1 (((matched_marks _).height j).symm ▸ (seamPole _ _).1.2)
    rw [norm_centreCoord (by linarith)]
    exact Rs.trans (by nlinarith)
  have lam0 (t : ℝ) : 0 < annulusRadius u t := annulusRadius_pos hu hu1 t
  refine sheet_charts_continuity (L := fun F => (referenceLift γ b d F, forceShift γ b d F, heightDilation τ (forceShift γ b d F))) (pure_le_nhdsWithin hF₀) ((cl F₀ hF₀).prodMk (cs τ F₀ hF₀)) hα hα1 hδ
    (fun j => div_pos R0 (lam0 _)) lam0 (by unfold annulusRadius; fun_prop) hw ?_ (fun q₀ hq₀ => ?_) fun ε hε => ?_
  · filter_upwards [self_mem_nhdsWithin] with F hF t θ
    obtain ⟨z, hz, r₃, h, a, α, K, K', B, gap, P, v, ZF, ZH, dF, dH, gF, gH, e⟩ := hY F hF
    change Y F (moveMap _ _ _ _ _ (t, θ + 2 * Real.pi)) = Y F (moveMap _ _ _ _ _ (t, θ))
    have h1 := moveMap_periodic ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) (t, θ)
    dsimp only at h1
    rw [h1, e]
    have h2 := gluedChart_periodic (R := 5 / 2 * Real.sqrt (referenceWaist γ b d)) (t := sheetTau (β := b) (matchedHeights (referenceData γ b d z))) (θ := mixAngle (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z)))
      (l := fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j)) (Z := Sum.elim ZF ZH) (doublingOuter_periodic (referenceData γ b d z) (τ := referenceWaist γ b d) (sideSheet (endSign r)))
      (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) (t, θ)).1 (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) (t, θ)).2
    rw [← h2]
    congr 1
    ext <;> simp
  · obtain ⟨𝒴, h𝒴⟩ := loc z₀ hz₀ mv F₀ hF₀ r q₀ hq₀
    exact ⟨𝒴, h𝒴 Y hY⟩
  · obtain ⟨T, hT, fin⟩ := fin ε hε
    refine ⟨max T (realizationCriticalHeight d + 3), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with F hF t θ D oD cD bD ht
    obtain ⟨z, hz, e⟩ := outer F₀ hF₀
    obtain ⟨z', hz', e'⟩ := outer F hF
    have hv (v) (hv : v ∈ D) : -1 < v.1 := by
      have := bD hv
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at this
      exact this.1.1
    have t3 := (le_max_right _ _).trans ht
    have pp (v : ℝ × ℝ) : patchPoint t θ 1 v = (t + v.1, θ + v.2) := by simp [patchPoint]
    have h := fin F₀ F hF₀' (mem_closedBall_zero_iff.mp hF) z z' hz hz' (sideSheet (endSign r)) t θ D oD cD bD ((le_max_left _ _).trans ht) fun v hv' => by linarith [hv v hv']
    refine ChartComparison.congr_both oD h (fun v hv' => ?_) fun v hv' => ?_
    · rw [pp]; exact e _ (by change _ ≤ t + v.1; linarith [hv v hv'])
    · rw [pp]; exact e' _ (by change _ ≤ t + v.1; linarith [hv v hv'])


end Steklov.Realization.Analytic
