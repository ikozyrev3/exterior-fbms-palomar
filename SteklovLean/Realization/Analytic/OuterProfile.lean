module

public import SteklovLean.Realization.Analytic.CollarShell
public import SteklovLean.Realization.Analytic.OuterBlend
public import SteklovLean.Realization.Analytic.OuterGraphForce
public import SteklovLean.Realization.Finite.ArticleDoublingPregluing

@[expose] public section

/-! **lem:continuity: the profile of the doubling across the circle `|x| = 4√τ` and the force.** Inside the circle the surface is the graph of the interpolation, outside it is the outer sheet. Both are given
by one smooth function of the finite data and the point. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter (cylinderPoint)
open Collar (markStrip strip_mem_shell strip_sheet sideSheet full_centres_far)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Profiles exist at every force of the ball: the chart of the collar has one. -/
theorem doubling_full_profile_exists (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F ∧
      ∃ h : fullGraphs (ForceBallField.referenceData γ b d z) (referenceWaist γ b d) d, ∀ (i : ZMod γ) (sign : ℝ), |sign| = 1 → ∃ (B gap f : ℝ × ℝ → ℝ), IsFullProfile hu hu1 h i B gap sign f := by
  obtain ⟨_, K, _, _, _, -, -, -, -, -, glue⟩ := matched_doubling_pregluing γ b (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, -, collar⟩ := full_collar_chart γ b (α₀ := 1 / 2) (K₀ := K) (by norm_num) (by norm_num)
  have half : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [glue, collar, half, self_mem_nhdsWithin] with d glue collar d2 d0
  obtain ⟨u0, u1⟩ := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)
  refine ⟨u0, u1, fun F hF => ?_⟩
  obtain ⟨z, hz, -, h, -, B, gap, -, -, -, data, -⟩ := glue F hF
  obtain ⟨_, _, col⟩ := collar F hF z hz
  refine ⟨z, hz, h, fun i sign hsg => ?_⟩
  obtain ⟨-, Z, ⟨f, _, e1, e2, e3, -⟩, -⟩ := col h i (B i) (gap i) (data i) sign hsg
  exact ⟨B i, gap i, f, e1, e2, e3⟩

/-- **The profile of the doubling depends on the force through `referenceLift` only.** For small `d`, every force `F₀` of the ball and every `5/4√τ < |x₀| < 22/5√τ` there is one function `T`,
smooth at `(referenceLift F₀, x₀)`, such that for the forces `F` of the ball near `F₀` and all points `x` near `x₀`, on both sides of the circle `|x| = 4√τ`, every profile of the surface is `T (referenceLift F, x)`. -/
theorem doubling_full_profile_and_force (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∃ (hu : 0 < u) (hu1 : u < 1), ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ sign : ℝ, |sign| = 1 → ∀ x₀ : ℂ, 5 / 4 * Real.sqrt τ < ‖x₀‖ → ‖x₀‖ < 22 / 5 * Real.sqrt τ → ∀ i : ZMod γ,
      ∃ T : LiftedData (ZMod γ) (ZMod b) × ℂ → ℝ, ContDiffAt ℝ ∞ T (referenceLift γ b d F₀, x₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (h : fullGraphs A τ d) (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ f : ℝ × ℝ → ℝ, IsFullProfile hu hu1 h i B gap sign f →
              f (y.2.re, y.2.im) = T (referenceLift γ b d y.1, y.2) := by
  obtain ⟨δ', -, full⟩ := doubling_full_bridges_and_force γ b
  obtain ⟨δ₁, h₁, shell⟩ := strip_mem_shell
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := min δ₁ (1 / 6)) (κ := 1) (by positivity) one_pos
  filter_upwards [full, doubling_full_sheet_points_at γ b, win, matched_centres γ b, full_centres_far 1, doubling_full_profile_exists γ b] with d full outF win cen far exist
  intro τ u
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨cont, full⟩ := full
  obtain ⟨hu, hu1, -, outF⟩ := outF
  have R4 : 2 * articleInitialErrorMatchingRadius τ = 5 * Real.sqrt τ := by unfold articleInitialErrorMatchingRadius articleInitialErrorRho; ring
  have xy (x : ℂ) : ‖((x.re, x.im) : ℝ × ℝ)‖ ≤ ‖x‖ := max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
  have flat (x : ℂ) : physicalRadiusFlatDisplacement (x.re, x.im) = ‖x‖ := by
    unfold physicalRadiusFlatDisplacement
    change Real.sqrt (articlePregluingRadiusSq (x.re, x.im)) = _
    rw [radiusSq_complex, Real.sqrt_sq (norm_nonneg _)]
  have cp : Continuous fun y : IndependentDoublingForces γ b × ℂ => (y.1, (y.2.re, y.2.im)) := by fun_prop
  refine ⟨hu, hu1, cont, fun F₀ hF₀ sign hsg x₀ l0 l1 i => ?_⟩
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  have x0 : ((x₀.re, x₀.im) : ℝ × ℝ) ≠ 0 := fun h => by
    have : x₀ = 0 := Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [this, norm_zero] at l0
    linarith
  have t : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => (referenceLift γ b d y.1, y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀)) (𝓝 (referenceLift γ b d F₀, x₀)) := by
    have t1 : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => y.1) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀)) (𝓝[closedBall 0 (d ^ 2)] F₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
    exact ((cont F₀ hF₀).tendsto.comp t1).prodMk_nhds (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
  have near : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀), 5 / 4 * Real.sqrt τ < ‖y.2‖ :=
    ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (lt_mem_nhds l0)).filter_mono nhdsWithin_le_nhds
  have near2 : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀), ‖y.2‖ < 22 / 5 * Real.sqrt τ :=
    ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (gt_mem_nhds l1)).filter_mono nhdsWithin_le_nhds
  have mem {x : ℂ} (h1 : Real.sqrt τ ≤ ‖x‖) (h2 : ‖x‖ ≤ 4 * Real.sqrt τ) : (x.re, x.im) ∈ fullAnnulus (Real.sqrt τ) := by
    change articlePregluingRadiusSq (x.re, x.im) ∈ Icc _ _
    rw [radiusSq_complex]
    exact ⟨pow_le_pow_left₀ s.le h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2⟩
  obtain ⟨c1, c2⟩ := (full F₀ hF₀' i).1 (x₀.re, x₀.im) (by rw [R4]; linarith [xy x₀])
  let 𝔅 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ := fun y => fullMiddle u δ' ((y.1.1 i).1, y.2)
  have c𝔅 : ContDiffAt ℝ ∞ 𝔅 (referenceLift γ b d F₀, (x₀.re, x₀.im)) := by
    have c0 : ContDiff ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => ((y.1.1 i).1, y.2)) := by fun_prop
    exact ContDiffAt.comp (referenceLift γ b d F₀, (x₀.re, x₀.im)) (g := fullMiddle u δ') c1 c0.contDiffAt
  let 𝔊 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ := fullGapLift u τ d δ' i
  let xy' : LiftedData (ZMod γ) (ZMod b) × ℂ → LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ := fun y => (y.1, (y.2.re, y.2.im))
  have cxy : ContDiffAt ℝ ∞ xy' (referenceLift γ b d F₀, x₀) :=
    contDiffAt_fst.prodMk ((Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).prodMk (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd))
  -- beyond the circle the points of the graph are points of the sheet
  have sheet (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F)
      (h : fullGraphs (ForceBallField.referenceData γ b d z) τ d) (B gap f : ℝ × ℝ → ℝ) (hf : IsFullProfile hu hu1 h i B gap sign f) (x : ℂ) (h4 : 4 * Real.sqrt τ ≤ ‖x‖) (h5 : ‖x‖ < 22 / 5 * Real.sqrt τ) :
      ∃ q : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh u), let p := ((ForceBallField.referenceData γ b d z).fullPole i).val
        fullSheetPlane hu hu1 p (doublingSheets τ d (ForceBallField.referenceData γ b d z) (sideSheet sign)) q = (x.re, x.im) ∧ Real.sqrt τ / 2 < centreDistance p q ∧ centreDistance p q < 15 * Real.sqrt τ ∧
        ‖cylinderPoleCoordinates p q‖ ≤ Real.sqrt τ ∧ fullPlace hu hu1 p (articlePregluingVerticalGraphPoint f (x.re, x.im)) = outerSheet u (doublingSheets τ d (ForceBallField.referenceData γ b d z) (sideSheet sign)) q := by
    let A := ForceBallField.referenceData γ b d z
    obtain ⟨-, _, _, _, hp, _, sm, -⟩ := win F hF z hz
    obtain ⟨sm1, sm2⟩ := le_min_iff.mp sm
    change Real.sqrt τ ≤ δ₁ at sm1
    change Real.sqrt τ ≤ 1 / 6 at sm2
    have h12 : 12 ≤ annulusRadius u (A.fullPole i).val.1 := far _ (cen F hF z hz i)
    obtain ⟨w, w1, w2⟩ := hf.2.2 x h4 (by linarith)
    have n1 := norm_sub_norm_le x w
    have n2 := norm_sub_norm_le w x
    rw [norm_sub_rev] at n1
    obtain ⟨d1, d2⟩ := shell hu hu1 (A.fullPole i).val (hp i) h12 _ s sm1 w (by linarith) (by linarith)
    have e := w2.trans (strip_sheet hu hu1 (A.fullPole i).val (hp i) h12 (by linarith) (doublingSheets τ d A (sideSheet sign)))
    refine ⟨_, ?_, d1, d2, ?_, e⟩
    · rw [fullSheetPlane, ← e, Homeomorph.symm_apply_apply, articlePregluingVerticalGraphProjection_point]
    · refine (congrArg norm (Collar.markStrip_coordinates hu hu1 (A.fullPole i).val (hp i) h12 (y := w) (by linarith)).2.1).trans_le ?_
      have l0 : 0 < annulusRadius u (A.fullPole i).val.1 := by linarith
      have k (t : ℝ) (ht : |t| ≤ ‖w‖) : |t / annulusRadius u (A.fullPole i).val.1| ≤ Real.sqrt τ := by
        rw [abs_div, abs_of_pos l0, div_le_iff₀ l0]
        nlinarith
      exact max_le (k _ (Complex.abs_re_le_norm w)) (k _ (Complex.abs_im_le_norm w))
  rcases lt_or_ge ‖x₀‖ (3 * Real.sqrt τ) with l3 | l3
  · -- on the plateau
    refine ⟨fun y => 𝔅 (xy' y) + sign * 𝔊 (xy' y), (ContDiffAt.comp (referenceLift γ b d F₀, x₀) (g := 𝔅) (f := xy') c𝔅 cxy).add
      (contDiffAt_const.mul (ContDiffAt.comp (referenceLift γ b d F₀, x₀) (g := 𝔊) (f := xy') (c2 x0) cxy)), ?_⟩
    have near3 : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀), ‖y.2‖ < 3 * Real.sqrt τ :=
      ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (gt_mem_nhds l3)).filter_mono nhdsWithin_le_nhds
    filter_upwards [near, near3, eventually_mem_nhdsWithin] with y h2 h3 hy z hz A h α K B gap data f hf
    obtain ⟨eB, eG⟩ := (full y.1 (mem_closedBall_zero_iff.mp hy.1) i).2 z hz α K B gap data
    rw [← hf.1 y.2 h2 h3.le]
    change B _ + sign * gap _ = _
    rw [eB _ (by rw [R4]; linarith [xy y.2]), eG _ (by rw [flat]; linarith) (by rw [flat]; linarith)]
  · have base : ((x₀.re, x₀.im) ∈ fullAnnulus (Real.sqrt τ) ∨ ∃ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d F₀ ∧ let A₀ := ForceBallField.referenceData γ b d z₀
        ∃ q₀ : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh u), fullSheetPlane hu hu1 (A₀.fullPole i).val (doublingSheets τ d A₀ (sideSheet sign)) q₀ = (x₀.re, x₀.im) ∧
          Real.sqrt τ / 2 < centreDistance (A₀.fullPole i).val q₀ ∧ centreDistance (A₀.fullPole i).val q₀ < 15 * Real.sqrt τ ∧ ‖cylinderPoleCoordinates (A₀.fullPole i).val q₀‖ ≤ Real.sqrt τ) := by
      rcases le_or_gt ‖x₀‖ (4 * Real.sqrt τ) with l4 | l4
      · exact .inl (mem (by linarith) l4)
      · obtain ⟨_, _, ex⟩ := exist
        obtain ⟨z₀, hz₀, h₀, pr⟩ := ex F₀ hF₀'
        obtain ⟨B₀, gap₀, f₀, hf₀⟩ := pr i sign hsg
        obtain ⟨q, a1, a2, a3, a4, -⟩ := sheet F₀ hF₀' z₀ hz₀ h₀ B₀ gap₀ f₀ hf₀ x₀ l4.le l1
        exact .inr ⟨z₀, hz₀, q, a1, a2, a3, a4⟩
    obtain ⟨W, Z, -, cZ, ev⟩ := outF F₀ hF₀ (sideSheet sign) i (x₀.re, x₀.im) base
    have near' := (cp.tendsto (F₀, x₀)).eventually (eventually_nhdsWithin_iff.mp ev)
    obtain ⟨T, cT, eT⟩ := exists_outer_blend le_rfl sign s (by linarith) c𝔅 (contDiffWithinAt_univ.mpr (c2 x0)) cZ
    refine ⟨T, contDiffWithinAt_univ.mp cT, ?_⟩
    have near3 : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀), 2 * Real.sqrt τ < ‖y.2‖ :=
      ((continuousAt_snd (p := (F₀, x₀))).norm.eventually (lt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
    filter_upwards [t.eventually eT, near3, near2, eventually_mem_nhdsWithin, near'.filter_mono nhdsWithin_le_nhds] with y h1 h2 h5 hy h3 z hz A h α K B gap data f hf
    obtain ⟨pts, graph⟩ := h3 ⟨hy.1, mem_univ _⟩ z hz
    rcases lt_or_ge ‖y.2‖ (4 * Real.sqrt τ) with h4 | h4
    · obtain ⟨eB, eG⟩ := (full y.1 (mem_closedBall_zero_iff.mp hy.1) i).2 z hz α K B gap data
      rw [← hf.2.1 y.2 h2.le h4 0 0 0 0 0]
      exact h1 _ B gap _ (eB _ (by rw [R4]; linarith [xy y.2])) (eG _ (by rw [flat]; linarith) (by rw [flat]; exact h4.le)) fun _ => (graph (mem (by linarith) h4.le)).2 h
    · obtain ⟨q, pl, d1, d2, -, e⟩ := sheet y.1 (mem_closedBall_zero_iff.mp hy.1) z hz h B gap f hf y.2 h4 h5
      have val := (pts q ⟨d1.le, d2.le⟩ pl).2 f e
      rw [val, ← h1 (fun _ => 0) (fun v => 𝔅 (referenceLift γ b d y.1, v)) (fun v => 𝔊 (referenceLift γ b d y.1, v)) (fun v => Z (referenceLift γ b d y.1, v)) rfl rfl fun _ => rfl]
      symm
      unfold articlePregluingThreeStageInterpolation
      rw [articlePregluingGraphBlend_eq_outer s.le (by linarith) _ _ _ (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) h2.le 2)]
      exact articlePregluingGraphBlend_eq_outer (by positivity) (by linarith) _ _ _ (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) h4 2)


end Steklov.Realization.Analytic
