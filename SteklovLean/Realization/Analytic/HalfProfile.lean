module

public import SteklovLean.Realization.Analytic.HalfGap
public import SteklovLean.Realization.Analytic.HalfGraphForce
public import SteklovLean.Realization.Analytic.OuterBlend
public import SteklovLean.Realization.Finite.ArticleDoublingPregluing

@[expose] public section

/-! **lem:continuity: the profile of the doubling at the boundary marks across `|x| = 4√τ` and the force.** -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter (cylinderPoint cylinderPoint_eq)
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
open Collar (side markPoint sideSheet halfMark half_sheet)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The point of the catenoid with marked coordinate `y` at a boundary mark. -/
theorem mark_source {c : ℝ} (hc : 0 < c) (φ : Real.Angle) {y : ℂ} (hy : 0 ≤ y.re) (hs : ‖y‖ ≤ c / 2) :
    cylinderPoint (Real.artanh c) (markPoint c φ.toReal y) = collarSource c φ (y.re, y.im) ∧ halfMark c φ (collarSource c φ (y.re, y.im)) = y := by
  constructor
  · have h : Real.artanh c ≤ (markPoint c φ.toReal y).1 := le_add_of_nonneg_right (div_nonneg hy hc.le)
    refine (cylinderPoint_eq h).trans (Prod.ext (Subtype.ext ?_) ?_)
    · change Real.artanh c + y.re / c = Real.artanh c + max (y.re / c) 0
      rw [max_eq_left (div_nonneg hy hc.le)]
    · change ((φ.toReal + y.im / c : ℝ) : Real.Angle) = φ + ((y.im / c : ℝ) : Real.Angle)
      rw [Real.Angle.coe_add, Real.Angle.coe_toReal]
  · have e := collarSource_lift hc φ (y.re, y.im) hy ((max_le (Complex.abs_re_le_norm y) (Complex.abs_im_le_norm y)).trans hs)
    unfold halfMark
    rw [e]
    exact Complex.ext (mul_inv_cancel_left₀ hc.ne' _) (mul_inv_cancel_left₀ hc.ne' _)

/-- A graph point which is the point of the sheet at marked coordinate `y`, read in the chart of the mark. -/
theorem mark_sheet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (φ : Real.Angle) {y x : ℂ} (hy : 0 ≤ y.re) (hs : ‖y‖ ≤ c / 2) (f : HalfCylinder (Real.artanh c) → ℝ) (v : ℝ × ℝ → ℝ) (hx : ‖x‖ < 1)
    (h : halfFrame c φ (sphereChart (articlePregluingVerticalGraphPoint v (x.re, x.im))) = endpoint (normalPhase c (markPoint c φ.toReal y), f (cylinderPoint (Real.artanh c) (markPoint c φ.toReal y)))) :
    let q := collarSource c φ (y.re, y.im)
    collarCoord c φ (outerSheet c f q) = (x.re, x.im) ∧ rimHeight c φ (outerSheet c f q) = v (x.re, x.im) := by
  intro q
  obtain ⟨e1, e2⟩ := mark_source hc φ hy hs
  obtain ⟨m1, -, m0⟩ := Collar.halfMark_point hc φ q
  have e3 : normalPhase c (markPoint c φ.toReal y) = (annulusCylinderPosition c q, articleAnnulusCylinderNormal c q) := by
    rw [← e2, m1]
    exact (Prod.ext (annulusCylinderPosition_eq_canonical_lift (boundaryCylinderPoint c φ) q) (fullNormal_lift (boundaryCylinderPoint c φ) q)).symm
  rw [e1, e3] at h
  have h' : halfFrame c φ (sphereChart (articlePregluingVerticalGraphPoint v (x.re, x.im))) = outerSheet c f q := h
  have r : sphereChartInverse (rimFrame c φ (outerSheet c f q)) = articlePregluingVerticalGraphPoint v (x.re, x.im) := by
    rw [← h', halfFrame_symm, LinearIsometryEquiv.symm_apply_apply]
    refine sphereChartInverse_leftInverse_of_denom_pos _ ?_
    have h1 : x.re < 1 := (le_abs_self _).trans_lt ((Complex.abs_re_le_norm x).trans_lt hx)
    have h2 : (articlePregluingVerticalGraphPoint v (x.re, x.im)).ofLp 0 = x.re := by simp [articlePregluingVerticalGraphPoint]
    unfold sphereChartDenom
    rw [h2]
    linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint v (x.re, x.im)‖]
  constructor
  · unfold collarCoord
    rw [r]
    simp [articleAnnulusVerticalCoordinates, articlePregluingVerticalGraphPoint]
  · unfold rimHeight
    rw [r]
    simp [articlePregluingVerticalGraphPoint]

/-- Profiles exist at every force of the ball, for one radius `r` of the collar atlas. -/
theorem doubling_half_profile_exists (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ r : ℝ, ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F ∧
      ∃ h : collarAtlas (ForceBallField.referenceData γ b d z) (referenceWaist γ b d) d r, ∀ (j : ZMod b) (sign : ℝ), |sign| = 1 → ∃ (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (f : ℝ × ℝ → ℝ), IsHalfProfile h j B gap sign f := by
  obtain ⟨r, _, L, _, _, -, -, -, -, -, glue⟩ := matched_doubling_pregluing γ b (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, -, collar⟩ := half_collar_chart_family (matched_doublingFamily γ b) (α₀ := 1 / 2) (K₀ := L) (r₃ := r) (by norm_num) (by norm_num)
  refine ⟨r, ?_⟩
  filter_upwards [glue, collar] with d glue collar F hF
  obtain ⟨z, hz, -, -, a, _, _, P, v, -, -, data, -⟩ := glue F hF
  refine ⟨z, hz, a, fun j sign hsg => ?_⟩
  obtain ⟨Z, ⟨f, _, e1, e2, e3, -⟩, -⟩ := collar _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩ a j (P j) (v j) (data j) sign hsg
  exact ⟨P j, v j, f, e1, e2, e3⟩

/-- **The profile of the doubling at the boundary marks depends on the force through `referenceLift` only**, for `5/4√τ < |x₀| < 22/5√τ`. As `doubling_full_profile_and_force`; the function `T` has six derivatives
on a full neighbourhood of the point and is the profile on the closed half plane, up to the straight edge. -/
theorem doubling_half_profile_and_force (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ sign : ℝ, |sign| = 1 → ∀ x₀ : ℂ, 0 ≤ x₀.re → 5 / 4 * Real.sqrt τ < ‖x₀‖ → ‖x₀‖ < 22 / 5 * Real.sqrt τ → ∀ j : ZMod b,
      ∃ T : LiftedData (ZMod γ) (ZMod b) × ℂ → ℝ, ContDiffAt ℝ 6 T (referenceLift γ b d F₀, x₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, x₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (r : ℝ) (h : collarAtlas A τ d r) (α K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v → ∀ f : ℝ × ℝ → ℝ, IsHalfProfile h j B v sign f →
              f (y.2.re, y.2.im) = T (referenceLift γ b d y.1, y.2) := by
  obtain ⟨r', -, half⟩ := doubling_half_bridges_germ γ b
  obtain ⟨δ₁, h₁, box⟩ := collarSource_bounds
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := min δ₁ (1 / 40)) (κ := 1) (by positivity) one_pos
  obtain ⟨_, exist⟩ := doubling_half_profile_exists γ b
  have half2 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [half, doubling_half_sheet_points_at γ b, win, half2, self_mem_nhdsWithin, exist] with d half outH win d2 d0 exist
  have d0 : (0 : ℝ) < d := d0
  intro τ
  let u := realizationCriticalParameter d
  have u2 : 1 / 2 ≤ u := realizationCriticalParameter_ge_half d2.le
  have hu : 0 < u := by linarith
  have hu1 : u < 1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)).2
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨cmid, half⟩ := half
  obtain ⟨cont, outH⟩ := outH
  have xy (x : ℂ) : ‖((x.re, x.im) : ℝ × ℝ)‖ ≤ ‖x‖ := max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
  have flat (x : ℂ) : physicalRadiusFlatDisplacement (x.re, x.im) = ‖x‖ := by
    unfold physicalRadiusFlatDisplacement
    change Real.sqrt (articlePregluingRadiusSq (x.re, x.im)) = _
    rw [radiusSq_complex, Real.sqrt_sq (norm_nonneg _)]
  have cp : Continuous fun y : IndependentDoublingForces γ b × ℂ => (y.1, (y.2.re, y.2.im)) := by fun_prop
  refine ⟨cont, fun F₀ hF₀ sign hsg x₀ re0 l0 l1 j => ?_⟩
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  have x0 : ((x₀.re, x₀.im) : ℝ × ℝ) ≠ 0 := fun h => by
    have : x₀ = 0 := Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [this, norm_zero] at l0
    linarith
  let N : Filter (IndependentDoublingForces γ b × ℂ) := 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, x₀)
  have t : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => (referenceLift γ b d y.1, y.2)) N (𝓝 (referenceLift γ b d F₀, x₀)) := by
    have t1 : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => y.1) N (𝓝[closedBall 0 (d ^ 2)] F₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
    exact ((cont F₀ hF₀).tendsto.comp t1).prodMk_nhds (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
  have near : ∀ᶠ y in N, 5 / 4 * Real.sqrt τ < ‖y.2‖ := ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (lt_mem_nhds l0)).filter_mono nhdsWithin_le_nhds
  have near2 : ∀ᶠ y in N, ‖y.2‖ < 22 / 5 * Real.sqrt τ := ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (gt_mem_nhds l1)).filter_mono nhdsWithin_le_nhds
  let 𝔅 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ := fun y => halfMiddle r' u y.2
  let 𝔊 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ := halfGapLift r' u τ d j
  let xy' : LiftedData (ZMod γ) (ZMod b) × ℂ → LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ := fun y => (y.1, (y.2.re, y.2.im))
  have cxy : ContDiffAt ℝ 6 xy' (referenceLift γ b d F₀, x₀) :=
    contDiffAt_fst.prodMk ((Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).prodMk (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd))
  -- beyond the circle the points of the graph are points of the sheet
  have sheet (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F) (r : ℝ)
      (h : collarAtlas (ForceBallField.referenceData γ b d z) τ d r) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (f : ℝ × ℝ → ℝ) (hf : IsHalfProfile h j B v sign f) (x : ℂ) (re : 0 ≤ x.re)
      (h4 : 4 * Real.sqrt τ ≤ ‖x‖) (h5 : ‖x‖ < 22 / 5 * Real.sqrt τ) :
      ∃ q ∈ collarSet (ForceBallField.referenceData γ b d z) (Real.sqrt τ), let φ := (ForceBallField.referenceData γ b d z).boundaryAngle j
        let Y := outerSheet u (doublingSheets τ d (ForceBallField.referenceData γ b d z) (sideSheet sign)) q
        centreDistance (boundaryCylinderPoint u φ) q ≤ 15 * Real.sqrt τ ∧ collarCoord u φ Y = (x.re, x.im) ∧ rimHeight u φ Y = f (x.re, x.im) := by
    let A := ForceBallField.referenceData γ b d z
    obtain ⟨-, -, -, -, -, -, sm, -, -, -, -, sep, -, -⟩ := win F hF z hz
    obtain ⟨sm1, sm2⟩ := le_min_iff.mp sm
    change Real.sqrt τ ≤ δ₁ at sm1
    change Real.sqrt τ ≤ 1 / 40 at sm2
    obtain ⟨w, w0, w1, w2⟩ := hf.2.2 x re h4 (by linarith)
    have w0 : 0 ≤ w.re := w0
    have n1 := norm_sub_norm_le x w
    have n2 := norm_sub_norm_le w x
    rw [norm_sub_rev] at n1
    have wl : 3 * Real.sqrt τ / 2 ≤ ‖((w.re, w.im) : ℝ × ℝ)‖ := by
      have := Complex.norm_le_abs_re_add_abs_im w
      have a := norm_fst_le ((w.re, w.im) : ℝ × ℝ)
      have b := norm_snd_le ((w.re, w.im) : ℝ × ℝ)
      rw [Real.norm_eq_abs] at a b
      linarith
    obtain ⟨-, b2, b3, b4⟩ := box u2 hu1 s sm1 (A.boundaryAngle j) (w.re, w.im) w0 wl ((xy w).trans (by linarith))
    let q := collarSource u (A.boundaryAngle j) (w.re, w.im)
    have hq : q ∈ collarSet A (Real.sqrt τ) := by
      refine ⟨fun e => ?_, b2⟩
      by_cases he : e = .inr j
      · subst he; exact b3
      · by_contra! h
        exact disjoint_left.mp (sep he) (show centreDistance (seamPole A e) q ≤ 16 * Real.sqrt τ by linarith) (show centreDistance (boundaryCylinderPoint u (A.boundaryAngle j)) q ≤ 16 * Real.sqrt τ by linarith)
    obtain ⟨e1, e2⟩ := mark_sheet hu hu1 (A.boundaryAngle j) w0 (by linarith) (doublingSheets τ d A (sideSheet sign)) f (by linarith) w2
    exact ⟨q, hq, b4, e1, e2⟩
  rcases lt_or_ge ‖x₀‖ (3 * Real.sqrt τ) with l3 | l3
  · -- on the plateau
    have c𝔅 : ContDiffAt ℝ 6 𝔅 (referenceLift γ b d F₀, (x₀.re, x₀.im)) :=
      ((cmid (x₀.re, x₀.im) ((xy x₀).trans (by linarith))).comp (referenceLift γ b d F₀, (x₀.re, x₀.im)) contDiffAt_snd).of_le (by simp)
    obtain ⟨G', cG, eG'⟩ := (half F₀ hF₀' j).1 (x₀.re, x₀.im) re0 x0 ((xy x₀).trans (by linarith))
    have germ : ∀ᶠ y in N, 0 ≤ y.2.re → 𝔊 (referenceLift γ b d y.1, (y.2.re, y.2.im)) = G' (referenceLift γ b d y.1, (y.2.re, y.2.im)) := t.eventually (cxy.continuousAt.eventually eG')
    refine ⟨fun y => 𝔅 (xy' y) + sign * G' (xy' y), (ContDiffAt.comp (referenceLift γ b d F₀, x₀) (g := 𝔅) (f := xy') c𝔅 cxy).add
      (contDiffAt_const.mul (ContDiffAt.comp (referenceLift γ b d F₀, x₀) (g := G') (f := xy') cG cxy)), ?_⟩
    change ∀ᶠ y in N, _
    have near3 : ∀ᶠ y in N, ‖y.2‖ < 3 * Real.sqrt τ := ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (gt_mem_nhds l3)).filter_mono nhdsWithin_le_nhds
    filter_upwards [near, near3, (eventually_mem_nhdsWithin : ∀ᶠ y in N, _), germ] with y h2 h3 hy h8 z hz A r h α K B v data f hf
    have re : 0 ≤ y.2.re := hy.2
    obtain ⟨eB, eG⟩ := (half y.1 (mem_closedBall_zero_iff.mp hy.1) j).2 z hz α K B v data
    rw [← hf.1 y.2 hy.2 h2 h3.le]
    change uncurry B _ + sign * gapPlane v _ = _
    rw [eB _ ((xy y.2).trans (by linarith)), eG (y.2.re, y.2.im) ⟨re, by rw [radiusSq_complex]; exact pow_le_pow_left₀ s.le (by linarith) 2, by rw [radiusSq_complex]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2⟩]
    exact congrArg (fun t => 𝔅 (referenceLift γ b d y.1, (y.2.re, y.2.im)) + sign * t) (h8 re)
  · have x2 : 19 / 10 * Real.sqrt τ < ‖((x₀.re, x₀.im) : ℝ × ℝ)‖ := by
      have h := (physicalRadiusFlatDisplacement_sq ((x₀.re, x₀.im) : ℝ × ℝ))
      rw [flat] at h
      have a := norm_fst_le ((x₀.re, x₀.im) : ℝ × ℝ)
      have b := norm_snd_le ((x₀.re, x₀.im) : ℝ × ℝ)
      rw [Real.norm_eq_abs] at a b
      have a2 := pow_le_pow_left₀ (abs_nonneg _) a 2
      have b2 := pow_le_pow_left₀ (abs_nonneg _) b 2
      rw [sq_abs] at a2 b2
      by_contra! hh
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      have h4 := pow_le_pow_left₀ (by positivity) l3 2
      simp only at h a2 b2
      nlinarith [sq_pos_of_pos s]
    have base : ((x₀.re, x₀.im) ∈ BridgeScale.halfAnnulus (Real.sqrt τ) ∨ 19 / 10 * Real.sqrt τ < ‖((x₀.re, x₀.im) : ℝ × ℝ)‖ ∧ ‖((x₀.re, x₀.im) : ℝ × ℝ)‖ < 22 / 5 * Real.sqrt τ ∧
        ∃ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d F₀ ∧ let A₀ := ForceBallField.referenceData γ b d z₀
          let c := realizationCriticalParameter d
          ∃ q₀ ∈ collarSet A₀ (Real.sqrt τ), centreDistance (boundaryCylinderPoint c (A₀.boundaryAngle j)) q₀ ≤ 15 * Real.sqrt τ ∧
            collarCoord c (A₀.boundaryAngle j) (outerSheet c (doublingSheets τ d A₀ (sideSheet sign)) q₀) = (x₀.re, x₀.im)) := by
      rcases le_or_gt ‖x₀‖ (4 * Real.sqrt τ) with l4 | l4
      · exact .inl ⟨re0, by rw [flat]; exact l3, by rw [flat]; exact l4⟩
      · obtain ⟨z₀, hz₀, h₀, pr⟩ := exist F₀ hF₀'
        obtain ⟨B₀, gap₀, f₀, hf₀⟩ := pr j sign hsg
        obtain ⟨q, a1, a2, a3, -⟩ := sheet F₀ hF₀' z₀ hz₀ _ h₀ B₀ gap₀ f₀ hf₀ x₀ re0 l4.le l1
        exact .inr ⟨x2, (xy x₀).trans_lt l1, z₀, hz₀, q, a1, a2, a3⟩
    obtain ⟨W, Z, -, cZ, ev⟩ := outH F₀ hF₀ (sideSheet sign) j (x₀.re, x₀.im) base
    have near' := (cp.tendsto (F₀, x₀)).eventually (eventually_nhdsWithin_iff.mp ev)
    rcases le_or_gt ‖x₀‖ (4 * Real.sqrt τ) with l4 | l4
    · have c𝔅 : ContDiffAt ℝ 6 𝔅 (referenceLift γ b d F₀, (x₀.re, x₀.im)) :=
        ((cmid (x₀.re, x₀.im) ((xy x₀).trans l4)).comp (referenceLift γ b d F₀, (x₀.re, x₀.im)) contDiffAt_snd).of_le (by simp)
      obtain ⟨G', cG, eG'⟩ := (half F₀ hF₀' j).1 (x₀.re, x₀.im) re0 x0 ((xy x₀).trans l4)
      have germ : ∀ᶠ y in N, 0 ≤ y.2.re → 𝔊 (referenceLift γ b d y.1, (y.2.re, y.2.im)) = G' (referenceLift γ b d y.1, (y.2.re, y.2.im)) := t.eventually (cxy.continuousAt.eventually eG')
      obtain ⟨T, cT, eT⟩ := exists_outer_blend (by simp) sign s (by linarith) c𝔅 (contDiffWithinAt_univ.mpr cG) cZ
      refine ⟨T, contDiffWithinAt_univ.mp cT, ?_⟩
      change ∀ᶠ y in N, _
      have near3 : ∀ᶠ y in N, 2 * Real.sqrt τ < ‖y.2‖ := ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (lt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
      filter_upwards [t.eventually eT, near3, near2, (eventually_mem_nhdsWithin : ∀ᶠ y in N, _), near'.filter_mono nhdsWithin_le_nhds, germ] with y h1 h2 h5 hy h3 h8 z hz A r h α K B v data f hf
      have re : 0 ≤ y.2.re := hy.2
      obtain ⟨pts, graph⟩ := h3 ⟨hy.1, mem_univ _⟩ z hz
      rcases lt_or_ge ‖y.2‖ (4 * Real.sqrt τ) with h4 | h4
      · obtain ⟨eB, eG⟩ := (half y.1 (mem_closedBall_zero_iff.mp hy.1) j).2 z hz α K B v data
        rw [← hf.2.1 y.2 re h2.le h4 0 0 0 0]
        exact h1 _ (uncurry B) (gapPlane v) _ (eB _ ((xy y.2).trans h4.le))
          ((eG (y.2.re, y.2.im) ⟨re, by rw [radiusSq_complex]; exact pow_le_pow_left₀ s.le (by linarith) 2, by rw [radiusSq_complex]; exact pow_le_pow_left₀ (norm_nonneg _) h4.le 2⟩).trans (h8 re))
          fun h6 => (graph ⟨re, by rw [flat]; exact h6.le, by rw [flat]; exact h4.le⟩ r h).2
      · obtain ⟨q, hq, b4, e1, e2⟩ := sheet y.1 (mem_closedBall_zero_iff.mp hy.1) z hz r h B v f hf y.2 re h4 h5
        have val := (pts q hq b4 e1).2
        rw [← e2, val, ← h1 (fun _ => 0) (fun v => 𝔅 (referenceLift γ b d y.1, v)) (fun v => G' (referenceLift γ b d y.1, v)) (fun v => Z (referenceLift γ b d y.1, v)) rfl rfl fun _ => rfl]
        symm
        unfold articlePregluingThreeStageInterpolation
        rw [articlePregluingGraphBlend_eq_outer s.le (by linarith) _ _ _ (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) h2.le 2)]
        exact articlePregluingGraphBlend_eq_outer (by positivity) (by linarith) _ _ _ (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) h4 2)
    · -- on the outer sheet
      refine ⟨fun y => Z (xy' y), (ContDiffAt.comp (referenceLift γ b d F₀, x₀) (g := Z) (f := xy') cZ cxy), ?_⟩
      change ∀ᶠ y in N, _
      have near4 : ∀ᶠ y in N, 4 * Real.sqrt τ < ‖y.2‖ := ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (lt_mem_nhds l4)).filter_mono nhdsWithin_le_nhds
      filter_upwards [near4, near2, (eventually_mem_nhdsWithin : ∀ᶠ y in N, _), near'.filter_mono nhdsWithin_le_nhds] with y h4 h5 hy h3 z hz A r h α K B v data f hf
      obtain ⟨q, hq, b4, e1, e2⟩ := sheet y.1 (mem_closedBall_zero_iff.mp hy.1) z hz r h B v f hf y.2 hy.2 h4.le h5
      exact e2.symm.trans (((h3 ⟨hy.1, mem_univ _⟩ z hz).1 q hq b4 e1).2)


end Steklov.Realization.Analytic
