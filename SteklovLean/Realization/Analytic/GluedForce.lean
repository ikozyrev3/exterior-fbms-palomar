module

public import SteklovLean.Realization.Analytic.CollarForce
public import SteklovLean.Realization.Analytic.HalfCollarForce
public import SteklovLean.Realization.Analytic.OuterSheetForce

@[expose] public section

/-! **lem:continuity: the glued sheets of the doubling and the force.** The chart of a sheet is the collar chart near a centre and the outer sheet elsewhere. Outside the discs of radius `3R/4` about the centres it
is locally one function of the lifted finite data and the point, with six derivatives up to and across the boundary circle. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open Collar Neck
open Jets (centreMark)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem six_le : (6 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-- As `gluedChart_away`, from the values of the collar charts beyond `33R/20` only. -/
theorem gluedChart_of_far {J : Type} {R a : ℝ} {t θ l : J → ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient} (hl : ∀ j, 0 < l j) (hO : ∀ a b, O (a, b + 2 * Real.pi) = O (a, b))
    (hZ : ∀ j, ∀ y : ℂ, a ≤ t j + y.re / l j → 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z j y = O (centreMark (t j) (θ j) (l j) y)) {q : ℝ × ℝ} (hq : a ≤ q.1)
    (h : ∀ j, 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) : gluedChart R t θ l O Z q = O q := by
  unfold gluedChart pickDisc
  split_ifs with h'
  · set j := h'.choose
    have e := centreMark_centreCoord (hl j) (t j) (θ j) q
    have s : a ≤ t j + (centreCoord (t j) (θ j) (l j) q).re / l j := by
      have := congrArg Prod.fst e
      exact hq.trans_eq this.symm
    rw [hZ j _ s (h j) h'.choose_spec, e, periodic_int hO]
  · rfl

/-- The flat coordinate at a centre is smooth in the lifted data and the point where the angle is not opposite to the centre. -/
theorem centreFlat_smooth {U W : Type} [Fintype U] [Fintype W] (c : ℝ) (e : U ⊕ W) {y : LiftedData U W × ℝ × ℝ} (h : |wrap (y.2.2 - markAngle y.1 e)| < Real.pi) : ContDiffAt ℝ ∞ (centreFlat c e) y := by
  have h1 : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => markHeight c y.1 e := by
    rcases e with i | j
    · exact (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => (y.1.1 i).1)
    · exact contDiff_const
  have h2 : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => markAngle y.1 e := by
    rcases e with i | j
    · exact (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => (y.1.1 i).2)
    · exact (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => y.1.2.1 j)
  have h3 : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => annulusRadius c (markHeight c y.1 e) := (contDiff_const.mul Real.contDiff_cosh : ContDiff ℝ ∞ (annulusRadius c)).comp h1
  have h4 : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => y.2.2 - markAngle y.1 e := (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => y.2.2).sub h2
  have h5 : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => y.2.1 - markHeight c y.1 e := (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => y.2.1).sub h1
  let N : ℝ := 2 * Real.pi * round ((y.2.2 - markAngle y.1 e) / (2 * Real.pi))
  have g : ContDiff ℝ ∞ fun y : LiftedData U W × ℝ × ℝ => Complex.equivRealProdCLM.symm (annulusRadius c (markHeight c y.1 e) * (y.2.1 - markHeight c y.1 e), annulusRadius c (markHeight c y.1 e) * (y.2.2 - markAngle y.1 e - N)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((h3.mul h5).prodMk (h3.mul (h4.sub contDiff_const)))
  refine g.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h4.continuous.continuousAt.eventually (wrap_eventually h)] with v hv
  unfold centreFlat centreCoord
  rw [hv]
  exact Complex.ext (by simp) (by simp [N])

/-- The centres of the charts of a sheet are the lifted centres. -/
theorem matched_coord {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)} {P : LiftedData (ZMod γ) (ZMod b)} (L : IsLift A P) (j : Fin γ ⊕ Fin b)
    (q : ℝ × ℝ) : centreCoord (sheetTau (β := b) (matchedHeights A) j) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) j) (annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j)) q =
      centreFlat (realizationCriticalParameter d) (centreEquiv γ b j) (P, q) := by
  rcases j with i | j
  · have e : ((A.fullPole (residue γ i)).val.1 : ℝ) = (P.1 (residue γ i)).1 := L.height _
    change centreCoord ((A.fullPole (residue γ i)).val.1 : ℝ) (Real.Angle.toReal (A.fullPole (residue γ i)).val.2) (annulusRadius _ ((A.fullPole (residue γ i)).val.1 : ℝ)) q = centreCoord (P.1 (residue γ i)).1 (P.1 (residue γ i)).2 (annulusRadius _ (P.1 (residue γ i)).1) q
    rw [e]
    exact centreCoord_angle ((Real.Angle.coe_toReal _).trans (L.angle _)) q
  · exact centreCoord_angle ((Real.Angle.coe_toReal _).trans (L.boundary (residue b j))) q

theorem matched_marks {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)) :
    DoublingMarks A (centreEquiv γ b) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) := by
  constructor
  · rintro (i | j) <;> rfl
  · rintro (i | j)
    · exact Real.Angle.coe_toReal _
    · exact Real.Angle.coe_toReal _

/-- **The glued sheets of the doubling depend on the force through `referenceLift` only.** Let `C` be the constant of the collar charts. For small `d`, every force `F₀` of the ball and every point `q₀` of the closed sheet
at flat distance more than `3/4 R` from all centres, `R = 5/2 √τ`, there is one function `𝒳` with six derivatives on a full neighbourhood of `(referenceLift F₀, q₀)`, such that for the forces `F` of the ball near `F₀`
and the points `q` of the closed sheet near `q₀` the chart of the sheet, glued from the outer sheet and any collar charts of the explicit form, has the value `𝒳 (referenceLift F, q)` at `q`. -/
theorem doubling_glued_sheet_and_force (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∃ (hu : 0 < u) (hu1 : u < 1), ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (r : Bool) (q₀ : ℝ × ℝ), Real.artanh u ≤ q₀.1 →
      (∀ e, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖centreFlat u e (referenceLift γ b d F₀, q₀)‖) →
      ∃ 𝒳 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ 6 𝒳 (referenceLift γ b d F₀, q₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (r₃ : ℝ) (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (α K K' : ℝ) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
              (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α K' j (P j) (v j)) → ∀ (ZF : Fin γ → ℂ → ExteriorAmbient) (ZH : Fin b → ℂ → ExteriorAmbient),
              (∀ j, IsFullCollarGraph hu hu1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C (ZF j)) →
              (∀ j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C (ZH j)) →
              gluedChart (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) (fun j => annulusRadius u (sheetTau (β := b) (matchedHeights A) j))
                (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim ZF ZH) y.2 = 𝒳 (referenceLift γ b d y.1, y.2) := by
  obtain ⟨ε, hε, seam⟩ := (matched_doublingFamily γ b).seam
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨_, exist⟩ := doubling_half_profile_exists γ b
  filter_upwards [doubling_full_chart_and_force γ b hC, doubling_half_chart_and_force γ b hC, doubling_outer_and_force γ b, seam, win,
    waist_eventually gp (root_log_small (show 0 < min (1 / 100) (ε / 20) by positivity)), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds,
    exist] with d full half outer seam win small hd hd1 exist
  change 0 < d at hd
  intro τ u
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨hu, hu1, cont, full⟩ := full
  replace half := half.2
  refine ⟨hu, hu1, fun F₀ hF₀ r q₀ hq₀ away => ?_⟩
  let L := referenceLift γ b d
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  obtain ⟨z₀, hz₀, -⟩ := exist F₀ hF₀'
  have small := small _ (win F₀ hF₀' z₀ hz₀).1
  change Real.sqrt τ ≤ _ ∧ _ at small
  have s1 : Real.sqrt τ ≤ 1 / 100 := small.1.trans (min_le_left _ _)
  have s2 : Real.sqrt τ ≤ ε / 20 := small.1.trans (min_le_right _ _)
  set R := 5 / 2 * Real.sqrt τ with hR
  have R0 : 0 < R := by positivity
  have hsign : |endSign r| = 1 := by cases r <;> simp [endSign]
  have lh (t : ℝ) (h : Real.artanh u ≤ t) : 1 / 2 ≤ annulusRadius u t := Jets.radius_half (realizationCriticalParameter_ge_half hd1.le) hu1 h
  -- the centres are apart
  have apart (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F) :
      let A := ForceBallField.referenceData γ b d z
      CentresApart R (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) (fun j => annulusRadius u (sheetTau (β := b) (matchedHeights A) j)) :=
    (matched_marks _).apart (seam _ _ ⟨⟨F, z, mem_closedBall_zero_iff.mp hF, hz, rfl⟩, rfl⟩) (fun j => lh _ (((matched_marks _).height j).symm ▸ (seamPole _ _).1.2)) R0 (by rw [hR]; linarith)
  have tend : Tendsto (fun y : IndependentDoublingForces γ b × ℝ × ℝ => (L y.1, y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀)) (𝓝 (L F₀, q₀)) :=
    ((ContinuousWithinAt.comp (g := L) (f := fun y : IndependentDoublingForces γ b × ℝ × ℝ => y.1) (t := closedBall 0 (d ^ 2)) (cont F₀ hF₀) continuousWithinAt_fst fun v hv => hv.1).prodMk continuousWithinAt_snd).tendsto
  by_cases hj : ∃ j, ‖centreFlat u (centreEquiv γ b j) (L F₀, q₀)‖ < 7 / 4 * R
  · obtain ⟨j, hj⟩ := hj
    have near : ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀), ‖centreFlat u (centreEquiv γ b j) (L y.1, y.2)‖ < 37 / 20 * R :=
      tend.eventually ((centreFlat_continuousAt hu hu1 _).continuousAt.eventually (gt_mem_nhds (hj.trans (by linarith))))
    -- the flat coordinate is smooth
    have sm : ContDiffAt ℝ ∞ (centreFlat u (centreEquiv γ b j)) (L F₀, q₀) := by
      refine centreFlat_smooth u _ ?_
      have h1 : ‖centreCoord _ _ _ q₀‖ < 7 / 4 * R := hj
      rw [norm_centreCoord (annulusRadius_pos hu hu1 _)] at h1
      have h2 := abs_wrap_le_holeDist (markHeight u (L F₀) (centreEquiv γ b j)) (markAngle (L F₀) (centreEquiv γ b j)) q₀
      have h3 := lh (markHeight u (L F₀) (centreEquiv γ b j)) ((lift_seamPole (referenceLift_isLift γ b hz₀) _).1.symm ▸ (seamPole _ _).1.2)
      have h4 := (abs_nonneg _).trans h2
      have h5 := mul_le_mul_of_nonneg_right h3 h4
      have h6 := Real.pi_gt_three
      refine h2.trans_lt ?_
      rw [hR] at h1
      linarith
    have pair : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => (y.1, centreFlat u (centreEquiv γ b j) y)) (L F₀, q₀) := contDiffAt_fst.prodMk sm
    have cz : Tendsto (fun y : IndependentDoublingForces γ b × ℝ × ℝ => (y.1, centreFlat u (centreEquiv γ b j) (L y.1, y.2))) (𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀))
        (𝓝 (F₀, centreFlat u (centreEquiv γ b j) (L F₀, q₀))) := (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds (sm.continuousAt.tendsto.comp tend)
    rcases j with i | i
    · obtain ⟨𝒵, h𝒵, eq⟩ := full F₀ hF₀ (endSign r) hsign _ (away (centreEquiv γ b (.inl i))) hj (residue γ i)
      refine ⟨fun y => 𝒵 (y.1, centreFlat u (centreEquiv γ b (.inl i)) y), (ContDiffAt.comp (L F₀, q₀) h𝒵 pair).of_le six_le, ?_⟩
      have t' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := closedBall 0 (d ^ 2) ×ˢ univ) _ cz (by
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        exact ⟨hy.1, mem_univ _⟩)
      filter_upwards [near, t'.eventually eq, eventually_mem_nhdsWithin] with y h1 h2 hy z hz
      intro A r₃ h a α K K' B gap P v dF dH ZF ZH gF gH
      have co := matched_coord (referenceLift_isLift γ b hz) (.inl i) y.2
      refine (gluedChart_near (apart y.1 hy.1 z hz) (j := .inl i) ?_).trans ?_
      · exact (congrArg norm co).trans_lt h1
      · exact (congrArg (ZF i) co).trans (h2 z hz h α K (B _) (gap _) (dF _) (ZF i) (gF i))
    · have re0 (F) (q : ℝ × ℝ) (hq : Real.artanh u ≤ q.1) : 0 ≤ (centreFlat u (centreEquiv γ b (.inr i)) (L F, q)).re := mul_nonneg (annulusRadius_pos hu hu1 _).le (sub_nonneg.mpr hq)
      obtain ⟨𝒵, h𝒵, eq⟩ := half F₀ hF₀ (endSign r) hsign _ (re0 F₀ q₀ hq₀) (away (centreEquiv γ b (.inr i))) hj (residue b i)
      refine ⟨fun y => 𝒵 (y.1, centreFlat u (centreEquiv γ b (.inr i)) y), ContDiffAt.comp (L F₀, q₀) h𝒵 (pair.of_le six_le), ?_⟩
      have t' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := closedBall 0 (d ^ 2) ×ˢ {x : ℂ | 0 ≤ x.re}) _ cz (by
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        exact ⟨hy.1, re0 y.1 y.2 hy.2⟩)
      filter_upwards [near, t'.eventually eq, eventually_mem_nhdsWithin] with y h1 h2 hy z hz
      intro A r₃ h a α K K' B gap P v dF dH ZF ZH gF gH
      have co := matched_coord (referenceLift_isLift γ b hz) (.inr i) y.2
      refine (gluedChart_near (apart y.1 hy.1 z hz) (j := .inr i) ?_).trans ?_
      · exact (congrArg norm co).trans_lt h1
      · exact (congrArg (ZH i) co).trans (h2 z hz r₃ a α K' (P _) (v _) (dH _) (ZH i) (gH i))
  · push Not at hj
    obtain ⟨𝒪, h𝒪, eq⟩ := outer F₀ hF₀ (sideSheet (endSign r)) q₀ hq₀ fun e => by
      have h := hj ((centreEquiv γ b).symm e)
      rw [Equiv.apply_symm_apply] at h
      exact le_trans (by rw [hR]; linarith) h
    refine ⟨𝒪, h𝒪.of_le six_le, ?_⟩
    have far : ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀), ∀ j, 33 / 20 * R < ‖centreFlat u (centreEquiv γ b j) (L y.1, y.2)‖ :=
      eventually_all.mpr fun j => tend.eventually ((centreFlat_continuousAt hu hu1 _).continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le (by linarith) (hj j))))
    filter_upwards [far, eq, eventually_mem_nhdsWithin] with y h1 h2 hy z hz
    intro A r₃ h a α K K' B gap P v dF dH ZF ZH gF gH
    refine (gluedChart_of_far (a := Real.artanh u) (fun j => annulusRadius_pos hu hu1 _) (doublingOuter_periodic A _) ?_ hy.2 fun j => ?_).trans (h2 z hz)
    · rintro (i | i) w w0 w1 w2
      · refine (((gF i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2) w w1 w2).trans ?_
        exact (doublingOuter_eq A _ w0).symm
      · have nn : 0 ≤ w.re := by
          have h0 : Real.artanh u ≤ Real.artanh u + w.re / annulusRadius u (Real.artanh u) := w0
          have := mul_nonneg (show 0 ≤ w.re / annulusRadius u (Real.artanh u) by linarith) (annulusRadius_pos hu hu1 (Real.artanh u)).le
          rwa [div_mul_cancel₀ _ (annulusRadius_pos hu hu1 (Real.artanh u)).ne'] at this
        have m : centreMark (Real.artanh u) (Real.Angle.toReal (A.boundaryAngle (residue b i))) (annulusRadius u (Real.artanh u)) w = markPoint u (Real.Angle.toReal (A.boundaryAngle (residue b i))) w := by
          unfold centreMark markPoint
          rw [annulusRadius_boundary hu hu1]
        refine (((gH i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2) w nn w1 w2).trans ?_
        change _ = doublingOuter d τ A _ (centreMark (Real.artanh u) (Real.Angle.toReal (A.boundaryAngle (residue b i))) (annulusRadius u (Real.artanh u)) w)
        rw [m]
        exact (doublingOuter_eq A _ (le_add_of_nonneg_right (div_nonneg nn hu.le))).symm
    · exact (h1 j).le.trans_eq (congrArg norm (matched_coord (referenceLift_isLift γ b hz) j y.2)).symm


end Steklov.Realization.Analytic
