module

public import SteklovLean.Realization.Analytic.TubeForce

@[expose] public section

/-! **lem:continuity: the collar charts of the doubling at the full centres and the force.** In the explicit form of `IsFullCollarGraph` the chart is the point of the surface on the normal of the catenoid at
`Φ y`. The collar map `Φ`, the height and hence the chart are locally one smooth function of the finite data and the point `y`. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter (cylinderPoint)
open Collar
open Jets (centreMark)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Near the centre the tube does not contract distances by more than a factor `2`. -/
theorem tubeLift_lower : ∃ r : ℝ, 0 < r ∧ ∀ (c : ℝ) (_ : 0 < c) (_ : c < 1) (t : ℝ), 12 ≤ annulusRadius c t → ∀ v w : ℂ × ℝ, ‖v‖ < r → ‖w‖ < r →
    ‖v - w‖ ≤ 2 * ‖tubeLift c (t, v) - tubeLift c (t, w)‖ := by
  obtain ⟨r, hr, small⟩ := tubeLift_deriv
  refine ⟨r, hr, fun c hc hc1 t h12 v w hv hw => ?_⟩
  have sm : ContDiff ℝ ∞ fun v => tubeLift c (t, v) := (tubeLift_smooth hc hc1).comp (contDiff_const.prodMk contDiff_id)
  have h := (convex_ball (0 : ℂ × ℝ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun v => tubeLift c (t, v) - v)
    (f' := fun v => fderiv ℝ (fun v => tubeLift c (t, v)) v - ContinuousLinearMap.id ℝ (ℂ × ℝ))
    (fun x _ => ((sm.differentiable (by simp) x).hasFDerivAt.sub (hasFDerivAt_id x)).hasFDerivWithinAt) (fun x hx => small c hc hc1 t h12 x (mem_ball_zero_iff.mp hx))
    (mem_ball_zero_iff.mpr hw) (mem_ball_zero_iff.mpr hv)
  have e : v - w = (tubeLift c (t, v) - tubeLift c (t, w)) - ((tubeLift c (t, v) - v) - (tubeLift c (t, w) - w)) := by abel
  have h2 := norm_sub_le (tubeLift c (t, v) - tubeLift c (t, w)) ((tubeLift c (t, v) - v) - (tubeLift c (t, w) - w))
  rw [← e] at h2
  linarith

/-- The point at the distance `s` on the normal of the catenoid at the marked coordinate `w` of the full centre `i`, as a function of the lifted data. -/
def normalPoint {U W : Type} [Fintype U] [Fintype W] (c : ℝ) (i : U) (z : LiftedData U W × (ℂ × ℝ)) : ExteriorAmbient :=
  let t := (z.1.1 i).1; let l := annulusRadius c t
  annulusPosition c (t + z.2.1.re / l) ((z.1.1 i).2 + z.2.1.im / l) + z.2.2 • annulusNormal (t + z.2.1.re / l) ((z.1.1 i).2 + z.2.1.im / l)

theorem normalPoint_smooth {U W : Type} [Fintype U] [Fintype W] {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (i : U) : ContDiff ℝ ∞ (normalPoint (W := W) c i) := by
  obtain ⟨p1, p2⟩ := annulusVectors_contDiff c
  have t : ContDiff ℝ ∞ fun z : LiftedData U W × (ℂ × ℝ) => (z.1.1 i).1 := by fun_prop
  have a : ContDiff ℝ ∞ fun z : LiftedData U W × (ℂ × ℝ) => (z.1.1 i).2 := by fun_prop
  have l : ContDiff ℝ ∞ fun z : LiftedData U W × (ℂ × ℝ) => annulusRadius c (z.1.1 i).1 := (contDiff_const.mul Real.contDiff_cosh : ContDiff ℝ ∞ (annulusRadius c)).comp t
  have l0 (z : LiftedData U W × (ℂ × ℝ)) : annulusRadius c (z.1.1 i).1 ≠ 0 := (annulusRadius_pos hc hc1 _).ne'
  have re : ContDiff ℝ ∞ fun z : LiftedData U W × (ℂ × ℝ) => z.2.1.re := Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have im : ContDiff ℝ ∞ fun z : LiftedData U W × (ℂ × ℝ) => z.2.1.im := Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have m : ContDiff ℝ ∞ fun z : LiftedData U W × (ℂ × ℝ) => ((z.1.1 i).1 + z.2.1.re / annulusRadius c (z.1.1 i).1, (z.1.1 i).2 + z.2.1.im / annulusRadius c (z.1.1 i).1) :=
    (t.add (re.div l l0)).prodMk (a.add (im.div l l0))
  exact (p1.comp m).add ((contDiff_snd.comp contDiff_snd).smul (p2.comp m))

theorem normalPoint_eq {U W : Type} [Fintype U] [Fintype W] {c : ℝ} {A : FiniteDoublingData c U W} {P : LiftedData U W} (L : IsLift A P) (i : U) (h12 : 12 ≤ annulusRadius c (P.1 i).1)
    {w : ℂ} {s : ℝ} (hw : ‖w‖ ≤ 1 / 2) (hs : |s| ≤ 1 / 2) :
    endpoint (normalPhase c (centreMark (A.fullPole i).val.1 (Real.Angle.toReal (A.fullPole i).val.2) (annulusRadius c (A.fullPole i).val.1) w), s) = normalPoint c i (P, (w, s)) := by
  rw [L.height i]
  let l := annulusRadius c (P.1 i).1
  let t := (P.1 i).1 + w.re / l
  let θ := Real.Angle.toReal (A.fullPole i).val.2
  have hN : ‖annulusNormal t (θ + w.im / l)‖ = 1 := by
    have h := annulusNormal_unit t (θ + w.im / l)
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t (θ + w.im / l))]
  refine (Jets.endpoint_flat (((far_radius _ h12 ((Complex.abs_re_le_norm w).trans hw))).trans (Jets.radius_le_norm c t (θ + w.im / l))) hN hs).trans ?_
  have ang : ((θ : ℝ) : Real.Angle) = ((P.1 i).2 : ℝ) := (Real.Angle.coe_toReal _).trans (L.angle i)
  have ec : Real.cos (θ + w.im / l) = Real.cos ((P.1 i).2 + w.im / l) := by
    rw [← Real.Angle.cos_coe, ← Real.Angle.cos_coe, Real.Angle.coe_add, Real.Angle.coe_add, ang]
  have es : Real.sin (θ + w.im / l) = Real.sin ((P.1 i).2 + w.im / l) := by
    rw [← Real.Angle.sin_coe, ← Real.Angle.sin_coe, Real.Angle.coe_add, Real.Angle.coe_add, ang]
  have e1 : annulusPosition c t (θ + w.im / l) = annulusPosition c t ((P.1 i).2 + w.im / l) := by
    unfold annulusPosition annulusCoordinates
    rw [ec, es]
  have e2 : annulusNormal t (θ + w.im / l) = annulusNormal t ((P.1 i).2 + w.im / l) := by
    unfold annulusNormal
    rw [ec, es]
  rw [e1, e2]
  rfl

/-- **The collar charts of the doubling at the full centres depend on the force through `referenceLift` only.** Let `C` be the constant of the charts. For small `d`, every force `F₀` of the ball and every `y₀`
with `3/4 R < |y₀| < 7/4 R`, `R = 5/2 √τ`, there is one function `𝒵`, smooth at `(referenceLift F₀, y₀)`, such that for the forces `F` of the ball near `F₀` and all `y` near `y₀` every chart of the explicit form
has the value `𝒵 (referenceLift F, y)` at `y`. -/
theorem doubling_full_chart_and_force (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∃ (hu : 0 < u) (hu1 : u < 1), ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ sign : ℝ, |sign| = 1 → ∀ y₀ : ℂ, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y₀‖ → ‖y₀‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → ∀ i : ZMod γ,
      ∃ 𝒵 : LiftedData (ZMod γ) (ZMod b) × ℂ → ExteriorAmbient, ContDiffAt ℝ ∞ 𝒵 (referenceLift γ b d F₀, y₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, y₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (h : fullGraphs A τ d) (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ Z : ℂ → ExteriorAmbient, IsFullCollarGraph hu hu1 h i B gap sign C Z →
              Z y.2 = 𝒵 (referenceLift γ b d y.1, y.2) := by
  obtain ⟨_, K, _, _, _, -, -, -, -, -, glue⟩ := matched_doubling_pregluing γ b (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, chart⟩ := full_collar_chart_explicit γ b (α₀ := 1 / 2) (K₀ := K) (by norm_num) (by norm_num)
  obtain ⟨r, hr, small⟩ := tubeLift_deriv
  obtain ⟨r', hr', lower⟩ := tubeLift_lower
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := min (1 / 20) (min r r' / 10)) (κ := 1) (by positivity) one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [doubling_full_profile_and_force γ b, doubling_full_height_and_force γ b, glue, chart, win, matched_centres γ b, full_centres_far 1,
    waist_eventually gp (root_log_small (show 0 < 1 / (200 * (C + C₁)) by positivity))] with d prof height glue chart win cen far sml
  intro τ u
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  have ρ2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨hu, hu1, cont, prof⟩ := prof
  obtain ⟨_, _, -, height⟩ := height
  refine ⟨hu, hu1, cont, fun F₀ hF₀ sign hsg y₀ l0 l1 i => ?_⟩
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  let L := referenceLift γ b d
  set R := 5 / 2 * Real.sqrt τ with hR
  have R0 : 0 < R := by positivity
  -- the constants are small
  obtain ⟨z₀, hz₀, -, h₀, -, B₀, gap₀, -, -, -, data₀, -⟩ := glue F₀ hF₀'
  obtain ⟨hv, -⟩ := win F₀ hF₀' z₀ hz₀
  obtain ⟨q1, q2, -⟩ := sml _ hv
  change Real.sqrt τ ≤ _ at q1
  change Real.sqrt τ * |Real.log τ| ≤ _ at q2
  rw [le_div_iff₀ (by positivity)] at q1 q2
  have sizes (C' : ℝ) (h0 : 0 < C') (h : C' ≤ C + C₁) : C' * τ ≤ R / 200 ∧ C' * (τ * |Real.log τ|) ≤ Real.sqrt τ := by
    have a0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
    have k1 : Real.sqrt τ * C' ≤ 1 / 200 := by nlinarith [mul_le_mul_of_nonneg_left h s.le]
    have k2 : Real.sqrt τ * |Real.log τ| * C' ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h a0]
    constructor
    · calc C' * τ = Real.sqrt τ * C' * Real.sqrt τ := by nth_rw 1 [← ρ2]; ring
        _ ≤ 1 / 200 * Real.sqrt τ := mul_le_mul_of_nonneg_right k1 s.le
        _ ≤ R / 200 := by rw [hR]; linarith
    · calc C' * (τ * |Real.log τ|) = Real.sqrt τ * |Real.log τ| * C' * Real.sqrt τ := by nth_rw 1 [← ρ2]; ring
        _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right k2 s.le
        _ = _ := one_mul _
  -- the tube of every force of the ball
  have tubes (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F) :
      Real.sqrt τ ≤ 1 / 20 ∧ Real.sqrt τ ≤ min r r' / 10 ∧ 12 ≤ annulusRadius u ((L F).1 i).1 ∧ ∀ v : ℂ × ℝ, ‖v‖ ≤ 1 / 2 →
        fullTube hu hu1 ((ForceBallField.referenceData γ b d z).fullPole i).val.1 (Real.Angle.toReal ((ForceBallField.referenceData γ b d z).fullPole i).val.2) v = tubeLift u (((L F).1 i).1, v) := by
    obtain ⟨-, _, _, _, hp, _, sm, -⟩ := win F hF z hz
    obtain ⟨sm1, sm2⟩ := le_min_iff.mp sm
    have h12 : 12 ≤ annulusRadius u ((ForceBallField.referenceData γ b d z).fullPole i).val.1 := far _ (cen F hF z hz i)
    have e := (referenceLift_isLift γ b hz).height i
    refine ⟨sm1, sm2, by rw [← e]; exact h12, fun v hv => ?_⟩
    rw [tubeLift_eq hu hu1 _ h12 hv, e]
  let 𝒯 : LiftedData (ZMod γ) (ZMod b) × (ℂ × ℝ) → ℂ × ℝ := fun y => tubeLift u ((y.1.1 i).1, y.2)
  have cT : ContDiff ℝ ∞ 𝒯 := (tubeLift_smooth hu hu1).comp (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData (ZMod γ) (ZMod b) × (ℂ × ℝ) => ((y.1.1 i).1, y.2))
  obtain ⟨sm1, sm2, far₀, tube₀⟩ := tubes F₀ hF₀' z₀ hz₀
  have r1 := min_le_left r r'
  have r2 := min_le_right r r'
  -- the points of the normal graph in the tube
  have ringpt {F : IndependentDoublingForces γ b} (hF : ‖F‖ ≤ d ^ 2) {z : AdmissibleCriticalDoublingCoordinates γ b d} (hz : z.val = input γ b (branchRadius γ b) d F)
      {f : ℝ × ℝ → ℝ} {x w : ℂ} {t : ℝ} (hw : ‖w‖ ≤ 7 * Real.sqrt τ) (ht : |t| ≤ 7 * Real.sqrt τ)
      (e : fullPlace hu hu1 ((ForceBallField.referenceData γ b d z).fullPole i).val (articlePregluingVerticalGraphPoint f (x.re, x.im)) =
        endpoint (normalPhase u (centreMark ((ForceBallField.referenceData γ b d z).fullPole i).val.1 (Real.Angle.toReal ((ForceBallField.referenceData γ b d z).fullPole i).val.2)
          (annulusRadius u ((ForceBallField.referenceData γ b d z).fullPole i).val.1) w), t)) : 𝒯 (L F, (w, t)) = (x, f (x.re, x.im)) := by
    have h := place_tube hu hu1 _ (v := f) (x := x) (y := w) (s := t) e
    exact ((tubes F hF z hz).2.2.2 _ (max_le (by change ‖w‖ ≤ _; linarith) (by change |t| ≤ _; linarith))).symm.trans h
  -- the base points over the cut
  have y00 : y₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  let x₀ := R • dir y₀
  have ncut {y : ℂ} (hy : y ≠ 0) : ‖R • dir y‖ = R := by rw [norm_smul, norm_dir hy, mul_one, Real.norm_of_nonneg R0.le]
  obtain ⟨T, cTf, ev⟩ := prof F₀ hF₀ sign hsg x₀ (by rw [ncut y00]; linarith) (by rw [ncut y00]; linarith) i
  obtain ⟨_, _, chart₀⟩ := chart F₀ hF₀' z₀ hz₀
  obtain ⟨-, Z₀, ⟨f₀, Φ₀, ξ₀, H₀, pf₀, -, form₀, move₀, cut₀, pt₀, -⟩, -⟩ := chart₀ h₀ i (B₀ i) (gap₀ i) (data₀ i) sign hsg
  change ∀ y : ℂ, y ≠ 0 → Φ₀ y = y + cutBump (‖y‖ / R) • (Φ₀ (R • dir y) - R • dir y) at form₀
  change ∀ y, ‖Φ₀ y - y‖ ≤ C₁ * τ at move₀
  change ∀ x : ℂ, ‖x‖ = R → _ at cut₀
  change ∀ y : ℂ, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ‖ξ₀ y‖ ≤ C₁ * τ ∧ |H₀ y| ≤ C₁ * (τ * |Real.log τ|) ∧ _ at pt₀
  obtain ⟨c1, c2⟩ := sizes C₁ hC₁ (by linarith)
  obtain ⟨c3, c4⟩ := sizes C hC (by linarith)
  have cutring {Φ : ℂ → ℂ} {x : ℂ} {t : ℝ} (hx : ‖x‖ = R) (h : ‖Φ x - x‖ ≤ t) (h2 : t ≤ R / 200) : 13 / 20 * R < ‖Φ x‖ ∧ ‖Φ x‖ < 37 / 20 * R := by
    have a1 := norm_sub_norm_le (Φ x) x
    have a2 := norm_sub_norm_le x (Φ x)
    rw [norm_sub_rev] at a2
    constructor <;> linarith
  let v₀ : ℂ × ℝ := (Φ₀ x₀, H₀ (Φ₀ x₀))
  obtain ⟨k1, k2⟩ := cutring (ncut y00) (move₀ x₀) c1
  have hv₀ : |v₀.2| ≤ Real.sqrt τ := (pt₀ _ k1 k2).2.1.trans c2
  have nv₀ : ‖v₀‖ ≤ 7 * Real.sqrt τ := max_le (by change ‖Φ₀ x₀‖ ≤ _; linarith) (by change |v₀.2| ≤ _; linarith)
  have e₀ : 𝒯 (L F₀, v₀) = (x₀, f₀ (x₀.re, x₀.im)) := ringpt hF₀' hz₀ (by linarith) (by linarith) (cut₀ x₀ (ncut y00))
  have dT : HasFDerivAt (fun v => 𝒯 (L F₀, v)) (fderiv ℝ (fun v => 𝒯 (L F₀, v)) v₀) v₀ := ((cT.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) v₀).hasFDerivAt
  obtain ⟨e, he⟩ := equiv_of_injective (D := fderiv ℝ (fun v => 𝒯 (L F₀, v)) v₀) ((injective_iff_map_eq_zero _).mpr fun v hv => by
    have h := ContinuousLinearMap.le_of_opNorm_le _ (small u hu hu1 _ far₀ v₀ (by linarith)) v
    rw [ContinuousLinearMap.sub_apply] at h
    change ‖fderiv ℝ (fun v => 𝒯 (L F₀, v)) v₀ v - v‖ ≤ _ at h
    rw [hv, zero_sub, norm_neg] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v]))
  rw [← he] at dT
  obtain ⟨g, cg, -, near⟩ := exists_local_solution (by simp) cT.contDiffAt dT
  have ev₀ : f₀ (x₀.re, x₀.im) = T (L F₀, x₀) := (ev.self_of_nhdsWithin ⟨hF₀, mem_univ _⟩) z₀ hz₀ h₀ _ _ _ _ (data₀ i) f₀ pf₀
  rw [e₀, ev₀] at cg
  let Yf : LiftedData (ZMod γ) (ZMod b) × ℂ → ℂ := fun y => (g (y.1, (y.2, T y))).1
  have cY : ContDiffAt ℝ ∞ Yf (L F₀, x₀) :=
    (ContDiffAt.comp (L F₀, x₀) (g := g) (f := fun z : LiftedData (ZMod γ) (ZMod b) × ℂ => (z.1, (z.2, T z))) cg (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk cTf))).fst
  have cL {α : Type} [TopologicalSpace α] (y : α) : ContinuousWithinAt (fun v : IndependentDoublingForces γ b × α => L v.1) (closedBall 0 (d ^ 2) ×ˢ univ) (F₀, y) :=
    ContinuousWithinAt.comp (g := L) (f := fun v : IndependentDoublingForces γ b × α => v.1) (t := closedBall 0 (d ^ 2)) (cont F₀ hF₀) continuousWithinAt_fst fun v hv => hv.1
  have base : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀), ∀ v : ℂ × ℝ, ‖v‖ ≤ 7 * Real.sqrt τ → 𝒯 (L y.1, v) = (y.2, T (L y.1, y.2)) → v.1 = Yf (L y.1, y.2) := by
    obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp near
    have cx : ContinuousWithinAt (fun y : IndependentDoublingForces γ b × ℂ => (L y.1, y.2)) (closedBall 0 (d ^ 2) ×ˢ univ) (F₀, x₀) := (cL x₀).prodMk continuousWithinAt_snd
    have t1 : ContinuousWithinAt (fun y : IndependentDoublingForces γ b × ℂ => 2 * ‖(y.2, T (L y.1, y.2)) - 𝒯 (L y.1, v₀)‖) (closedBall 0 (d ^ 2) ×ˢ univ) (F₀, x₀) :=
      continuousWithinAt_const.mul ((continuousWithinAt_snd.prodMk (ContinuousAt.comp_continuousWithinAt (g := T) (f := fun y : IndependentDoublingForces γ b × ℂ => (L y.1, y.2)) cTf.continuousAt cx)).sub
        (cT.continuous.continuousAt.comp_continuousWithinAt (f := fun y : IndependentDoublingForces γ b × ℂ => (L y.1, v₀)) ((cL x₀).prodMk continuousWithinAt_const))).norm
    have t2 := t1.tendsto.eventually (gt_mem_nhds (show 2 * ‖(x₀, T (L F₀, x₀)) - 𝒯 (L F₀, v₀)‖ < ε by rw [e₀, ev₀, sub_self, norm_zero, mul_zero]; exact hε))
    filter_upwards [t2, (cL x₀).tendsto.eventually (Metric.ball_mem_nhds _ hε), eventually_mem_nhdsWithin] with y h1 h2 hy v hv e
    obtain ⟨z, hz, -⟩ := glue y.1 (mem_closedBall_zero_iff.mp hy.1)
    obtain ⟨-, -, far', -⟩ := tubes y.1 (mem_closedBall_zero_iff.mp hy.1) z hz
    have h3 := lower u hu hu1 _ far' v v₀ (by linarith) (by linarith)
    change ‖v - v₀‖ ≤ 2 * ‖𝒯 (L y.1, v) - 𝒯 (L y.1, v₀)‖ at h3
    rw [e] at h3
    have h4 := near (y := (L y.1, v)) (max_lt h2 (by change dist v v₀ < ε; rw [dist_eq_norm]; exact h3.trans_lt h1))
    change g (L y.1, 𝒯 (L y.1, v)) = v at h4
    rw [e] at h4
    exact (congrArg Prod.fst h4).symm
  -- the collar map
  let Φf : LiftedData (ZMod γ) (ZMod b) × ℂ → ℂ := fun y => y.2 + cutBump (‖y.2‖ / R) • (Yf (y.1, R • dir y.2) - R • dir y.2)
  have cn : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => ‖y.2‖) (L F₀, y₀) := contDiffAt_snd.norm ℝ y00
  have cd : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => R • dir y.2) (L F₀, y₀) := by
    have h : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => ‖y.2‖⁻¹ • y.2) (L F₀, y₀) := (cn.inv (norm_ne_zero_iff.mpr y00)).smul contDiffAt_snd
    exact h.const_smul R
  have cΦ : ContDiffAt ℝ ∞ Φf (L F₀, y₀) := contDiffAt_snd.add ((cutBump.contDiff.contDiffAt.comp _ (cn.div_const R)).smul
    ((ContDiffAt.comp (L F₀, y₀) (g := Yf) (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => (y.1, R • dir y.2)) cY (contDiffAt_fst.prodMk cd)).sub cd))
  have c0 : ContinuousAt (fun y : ℂ => R • dir y) y₀ := by
    have : ContinuousAt (fun y : ℂ => ‖y‖⁻¹ • y) y₀ := (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr y00)).smul continuousAt_id
    exact this.const_smul R
  have toCut : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => (y.1, R • dir y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, y₀)) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, x₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuousAt_fst (p := (F₀, y₀))).prodMk (ContinuousAt.comp (g := fun y : ℂ => R • dir y) (f := fun y : IndependentDoublingForces γ b × ℂ => y.2) c0 continuousAt_snd)).continuousWithinAt.tendsto,
      eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1, mem_univ _⟩⟩
  have ne0 : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, y₀), y.2 ≠ 0 :=
    ((continuousAt_snd (p := (F₀, y₀))).eventually_ne y00).filter_mono nhdsWithin_le_nhds
  have collar : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, y₀), ∀ C' : ℝ, 0 < C' → C' ≤ C + C₁ →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 → let A := ForceBallField.referenceData γ b d z
        ∀ (h : fullGraphs A τ d) (α K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ (f : ℝ × ℝ → ℝ) (Φ : ℂ → ℂ) (H : ℂ → ℝ), IsFullProfile hu hu1 h i B gap sign f →
          (∀ y : ℂ, y ≠ 0 → Φ y = y + cutBump (‖y‖ / R) • (Φ (R • dir y) - R • dir y)) → (∀ y, ‖Φ y - y‖ ≤ C' * τ) →
          (∀ x : ℂ, ‖x‖ = R → fullPlace hu hu1 (A.fullPole i).val (articlePregluingVerticalGraphPoint f (x.re, x.im)) =
            endpoint (normalPhase u (centreMark (A.fullPole i).val.1 (Real.Angle.toReal (A.fullPole i).val.2) (annulusRadius u (A.fullPole i).val.1) (Φ x)), H (Φ x))) →
          (∀ y : ℂ, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → |H y| ≤ C' * (τ * |Real.log τ|)) → Φ y.2 = Φf (L y.1, y.2) := by
    filter_upwards [toCut.eventually base, toCut.eventually ev, ne0, eventually_mem_nhdsWithin] with y h1 h2 h3 hy C' p1 p2 z hz _ hg α K B gap data f Φ H hf form move cut bH
    obtain ⟨m1, m2⟩ := sizes C' p1 p2
    obtain ⟨k1, k2⟩ := cutring (ncut h3) (move _) m1
    have b1 := (bH _ k1 k2).trans m2
    have pt := ringpt (mem_closedBall_zero_iff.mp hy.1) hz (by linarith) (by linarith) (cut _ (ncut h3))
    rw [h2 z hz hg α K B gap data f hf] at pt
    have := h1 (Φ (R • dir y.2), H (Φ (R • dir y.2))) (max_le (by change ‖Φ (R • dir y.2)‖ ≤ _; linarith) (by change |_| ≤ _; linarith)) pt
    rw [form _ h3]
    change _ = y.2 + cutBump (‖y.2‖ / R) • (Yf (L y.1, R • dir y.2) - R • dir y.2)
    rw [← this]
  -- the height at the image of `y₀`
  let w₀ := Φf (L F₀, y₀)
  have ew : Φ₀ y₀ = w₀ := (collar.self_of_nhdsWithin ⟨hF₀, mem_univ _⟩) C₁ hC₁ (by linarith) z₀ hz₀ h₀ _ _ _ _ (data₀ i) f₀ Φ₀ H₀ pf₀ form₀ move₀ cut₀ fun y y1 y2 => (pt₀ y y1 y2).2.1
  have w1 : 7 / 10 * R < ‖w₀‖ := by
    have a := norm_sub_norm_le y₀ (Φ₀ y₀)
    rw [norm_sub_rev, ew] at a
    have b := move₀ y₀
    rw [ew] at b
    linarith
  have w2 : ‖w₀‖ < 7 / 4 * R := by
    rcases le_or_gt (5 / 4 * R) ‖y₀‖ with h | h
    · have z0 : cutBump (‖y₀‖ / R) = 0 := by
        refine cutBump.zero_of_le_dist ?_
        have h' : 5 / 4 ≤ ‖y₀‖ / R := by rw [le_div_iff₀ R0]; exact h
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        change (1 / 4 : ℝ) ≤ _
        linarith
      have : w₀ = y₀ := by
        change y₀ + cutBump (‖y₀‖ / R) • _ = y₀
        rw [z0, zero_smul, add_zero]
      rw [this]; exact l1
    · have a := norm_sub_norm_le (Φ₀ y₀) y₀
      have b := move₀ y₀
      rw [ew] at a b
      linarith
  obtain ⟨Xf, Sf, -, cS, sol⟩ := height F₀ hF₀ sign hsg w₀ w1 w2 i
  have cSΦ : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => Sf (y.1, Φf y)) (L F₀, y₀) :=
    ContDiffAt.comp (L F₀, y₀) (g := Sf) (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => (y.1, Φf y)) cS (contDiffAt_fst.prodMk cΦ)
  refine ⟨fun y => normalPoint u i (y.1, (Φf y, Sf (y.1, Φf y))), ContDiffAt.comp (L F₀, y₀) (g := normalPoint u i) (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => (y.1, (Φf y, Sf (y.1, Φf y))))
    (normalPoint_smooth hu hu1 i).contDiffAt (contDiffAt_fst.prodMk (cΦ.prodMk cSΦ)), ?_⟩
  have cw : ContinuousWithinAt (fun y : IndependentDoublingForces γ b × ℂ => Φf (L y.1, y.2)) (closedBall 0 (d ^ 2) ×ˢ univ) (F₀, y₀) :=
    ContinuousAt.comp_continuousWithinAt (g := Φf) (f := fun y : IndependentDoublingForces γ b × ℂ => (L y.1, y.2)) cΦ.continuousAt ((cL y₀).prodMk continuousWithinAt_snd)
  have toW : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => (y.1, Φf (L y.1, y.2))) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, y₀)) (𝓝[closedBall 0 (d ^ 2) ×ˢ univ] (F₀, w₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousWithinAt_fst.prodMk cw).tendsto, eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1, mem_univ _⟩⟩
  filter_upwards [collar, toW.eventually sol, cw.norm.tendsto.eventually (lt_mem_nhds w1), cw.norm.tendsto.eventually (gt_mem_nhds w2), eventually_mem_nhdsWithin]
    with y h1 h2 h3 h4 hy z hz _ hg α K B gap data Z hZ
  obtain ⟨f, Φ, ξ, H, hf, eZ, form, move, cut, pt, -⟩ := hZ
  change ∀ y : ℂ, y ≠ 0 → Φ y = y + cutBump (‖y‖ / R) • (Φ (R • dir y) - R • dir y) at form
  change ∀ y, ‖Φ y - y‖ ≤ C * τ at move
  change ∀ x : ℂ, ‖x‖ = R → _ at cut
  change ∀ y : ℂ, 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → ‖ξ y‖ ≤ C * τ ∧ |H y| ≤ C * (τ * |Real.log τ|) ∧ _ at pt
  have hF := mem_closedBall_zero_iff.mp hy.1
  have eΦ := h1 C hC (by linarith) z hz hg α K B gap data f Φ H hf form move cut fun y y1 y2 => (pt y y1 y2).2.1
  set w := Φf (L y.1, y.2) with hw
  obtain ⟨a1, a2, a3⟩ := pt w (by linarith) (by linarith)
  have b1 := a2.trans c4
  obtain ⟨-, eH⟩ := h2 z hz hg α K B gap data f hf (w + ξ w) (H w) (by rw [add_sub_cancel_left]; exact a1.trans c3) (by linarith) (place_tube hu hu1 _ a3)
  obtain ⟨-, -, far', -⟩ := tubes y.1 hF z hz
  rw [eZ y.2, eΦ]
  refine (normalPoint_eq (referenceLift_isLift γ b hz) i far' (by linarith) (by linarith)).trans ?_
  rw [eH]


end Steklov.Realization.Analytic
