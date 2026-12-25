module

public import SteklovLean.Realization.Analytic.HalfTubeForce

@[expose] public section

/-! **lem:continuity: the collar charts of the doubling at the boundary marks and the force.** As `CollarForce`, on the closed half plane: in the explicit form of `IsHalfCollarGraph` the collar map, the height and
the chart are locally one function of the finite data and the point `y`, with six derivatives up to and across the straight edge. The angle of the mark enters through the rotation `turn` only. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter (cylinderPoint)
open Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The rotation is smooth in the angle and the point. -/
theorem turn_smooth : ContDiff ℝ ∞ fun v : ℝ × ExteriorAmbient => turn v.1 v.2 := by
  change ContDiff ℝ ∞ fun v : ℝ × ExteriorAmbient => articleAnnulusAzimuthRotation (v.1 : Real.Angle) v.2
  refine contDiff_euclidean.mpr fun i => ?_
  have co (k : Fin 3) : ContDiff ℝ ∞ fun v : ℝ × ExteriorAmbient => v.2 k := (contDiff_euclidean.mp contDiff_snd) k
  have c : ContDiff ℝ ∞ fun v : ℝ × ExteriorAmbient => Real.cos v.1 := Real.contDiff_cos.comp contDiff_fst
  have s : ContDiff ℝ ∞ fun v : ℝ × ExteriorAmbient => Real.sin v.1 := Real.contDiff_sin.comp contDiff_fst
  fin_cases i <;> simp only [articleAnnulusAzimuthRotation, Real.Angle.cos_coe, Real.Angle.sin_coe]
  · exact (c.mul (co 0)).sub (s.mul (co 1))
  · exact (s.mul (co 0)).add (c.mul (co 1))
  · exact co 2

/-- **The base point of a normal, with parameters.** Let `𝒯 (p, ·)` be a tube which on `D` does not contract distances from `v₀` by more than a factor `2`. The base points of the solutions `v ∈ D` of
`𝒯 (p, v) = (x, T (p, x))` are near `(p₀, x₀)` one function of `(p, x)`, as smooth as the data. -/
theorem exists_base_function {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {𝒯 : P × (ℂ × ℝ) → ℂ × ℝ} {T : P × ℂ → ℝ} {p₀ : P} {v₀ : ℂ × ℝ} {x₀ : ℂ} {D : Set (ℂ × ℝ)}
    (cT : ContDiffAt ℝ 6 𝒯 (p₀, v₀)) (small : ‖fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀ - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ 1 / 2) (ct : ContDiffAt ℝ 6 T (p₀, x₀)) (e₀ : 𝒯 (p₀, v₀) = (x₀, T (p₀, x₀)))
    (lower : ∀ p, ∀ v ∈ D, ‖v - v₀‖ ≤ 2 * ‖𝒯 (p, v) - 𝒯 (p, v₀)‖) :
    ∃ Y : P × ℂ → ℂ, ContDiffAt ℝ 6 Y (p₀, x₀) ∧ ∀ᶠ q : P × ℂ in 𝓝 (p₀, x₀), ∀ v ∈ D, 𝒯 (q.1, v) = (q.2, T q) → v.1 = Y q := by
  have dT : HasFDerivAt (fun v => 𝒯 (p₀, v)) (fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀) v₀ :=
    (DifferentiableAt.comp v₀ (g := 𝒯) (f := fun v => (p₀, v)) (cT.differentiableAt (by norm_num)) (by fun_prop)).hasFDerivAt
  obtain ⟨e, he⟩ := equiv_of_injective (D := fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀) ((injective_iff_map_eq_zero _).mpr fun v hv => by
    have h := ContinuousLinearMap.le_of_opNorm_le _ small v
    rw [ContinuousLinearMap.sub_apply] at h
    change ‖fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀ v - v‖ ≤ _ at h
    rw [hv, zero_sub, norm_neg] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v]))
  rw [← he] at dT
  obtain ⟨g, cg, -, near⟩ := exists_local_solution (n := 6) (by norm_num) cT dT
  rw [e₀] at cg
  refine ⟨fun y => (g (y.1, (y.2, T y))).1,
    (ContDiffAt.comp (p₀, x₀) (g := g) (f := fun z : P × ℂ => (z.1, (z.2, T z))) cg (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk ct))).fst, ?_⟩
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp near
  have c1 : ContinuousAt (fun q : P × ℂ => (q.2, T q)) (p₀, x₀) := continuousAt_snd.prodMk ct.continuousAt
  have c2 : ContinuousAt (fun q : P × ℂ => 𝒯 (q.1, v₀)) (p₀, x₀) :=
    ContinuousAt.comp (g := 𝒯) (f := fun q : P × ℂ => (q.1, v₀)) cT.continuousAt (continuousAt_fst.prodMk continuousAt_const)
  have t1 : ContinuousAt (fun q : P × ℂ => 2 * ‖(q.2, T q) - 𝒯 (q.1, v₀)‖) (p₀, x₀) := continuousAt_const.mul (c1.sub c2).norm
  have t2 := t1.eventually (gt_mem_nhds (show 2 * ‖(x₀, T (p₀, x₀)) - 𝒯 (p₀, v₀)‖ < ε by rw [e₀, sub_self, norm_zero, mul_zero]; exact hε))
  filter_upwards [t2, (continuousAt_fst (p := (p₀, x₀))).eventually (Metric.ball_mem_nhds _ hε)] with q h1 h2 v hv e
  have h3 := lower q.1 v hv
  rw [e] at h3
  have h4 := near (y := (q.1, v)) (max_lt h2 (by change dist v v₀ < ε; rw [dist_eq_norm]; exact h3.trans_lt h1))
  change g (q.1, 𝒯 (q.1, v)) = v at h4
  rw [e] at h4
  exact (congrArg Prod.fst h4).symm

/-- **The collar charts of the doubling at the boundary marks depend on the force through `referenceLift` only.** As `doubling_full_chart_and_force`, for `y₀` in the closed half plane with
`3/4 R < |y₀| < 7/4 R`, `R = 5/2 √τ`. The function `𝒵` has six derivatives on a full neighbourhood of `(referenceLift F₀, y₀)`, also if `y₀` lies on the straight edge. -/
theorem doubling_half_chart_and_force (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    ContinuousOn (referenceLift γ b d) (closedBall 0 (d ^ 2)) ∧
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ sign : ℝ, |sign| = 1 → ∀ y₀ : ℂ, 0 ≤ y₀.re → 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y₀‖ → ‖y₀‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → ∀ j : ZMod b,
      ∃ 𝒵 : LiftedData (ZMod γ) (ZMod b) × ℂ → ExteriorAmbient, ContDiffAt ℝ 6 𝒵 (referenceLift γ b d F₀, y₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, y₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (r : ℝ) (h : collarAtlas A τ d r) (α K : ℝ) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α K j B gap → ∀ Z : ℂ → ExteriorAmbient, IsHalfCollarGraph h j B gap sign C Z →
              Z y.2 = 𝒵 (referenceLift γ b d y.1, y.2) := by
  obtain ⟨r₃, _, K, _, _, -, -, -, -, -, glue⟩ := matched_doubling_pregluing γ b (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, chart⟩ := half_collar_chart_family_explicit (matched_doublingFamily γ b) (α₀ := 1 / 2) (K₀ := K) (r₃ := r₃) (by norm_num) (by norm_num)
  obtain ⟨r, hr, tube⟩ := half_tube_radius
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := min (1 / 20) (r / 10)) (κ := 1) (by positivity) one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have half2 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [doubling_half_profile_and_force γ b, doubling_half_height_and_force γ b, glue, chart, win, half2, self_mem_nhdsWithin,
    waist_eventually gp (root_log_small (show 0 < 1 / (200 * (C + C₁)) by positivity))] with d prof height glue chart win d2 d0 sml
  change 0 < d at d0
  intro τ
  let u := realizationCriticalParameter d
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  have ρ2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨cont, prof⟩ := prof
  obtain ⟨-, height⟩ := height
  have u1 : 1 / 2 ≤ u := realizationCriticalParameter_ge_half d2.le
  have u2 : u ≤ 3 / 4 := by
    have h : u ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  obtain ⟨tb1, tb2, tb3, lower⟩ := tube u u1 u2
  refine ⟨cont, fun F₀ hF₀ sign hsg y₀ re0 l0 l1 j => ?_⟩
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  let L := referenceLift γ b d
  set R := 5 / 2 * Real.sqrt τ with hR
  have R0 : 0 < R := by positivity
  -- the constants are small
  obtain ⟨z₀, hz₀, -, -, h₀, _, _, B₀, gap₀, -, -, data₀, -⟩ := glue F₀ hF₀'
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
  obtain ⟨-, -, -, -, -, -, sm, -⟩ := win F₀ hF₀' z₀ hz₀
  obtain ⟨sm1, sm2⟩ := le_min_iff.mp sm
  change Real.sqrt τ ≤ _ at sm1
  change Real.sqrt τ ≤ _ at sm2
  let 𝒯 : LiftedData (ZMod γ) (ZMod b) × (ℂ × ℝ) → ℂ × ℝ := fun y => halfTube u 0 y.2
  have cT (P : LiftedData (ZMod γ) (ZMod b)) (v : ℂ × ℝ) (hv : ‖v‖ < r) : ContDiffAt ℝ ∞ 𝒯 (P, v) := ContDiffAt.comp (P, v) (g := halfTube u 0) (tb1 v hv).1 contDiffAt_snd
  -- the points of the normal graph in the tube
  have ringpt {P : LiftedData (ZMod γ) (ZMod b)} {θ : Real.Angle} {f : ℝ × ℝ → ℝ} {x w : ℂ} {t : ℝ} (hx : ‖x‖ ≤ 7 * Real.sqrt τ) (hw : ‖w‖ ≤ 7 * Real.sqrt τ) (ht : |t| ≤ 7 * Real.sqrt τ)
      (e : halfFrame u θ (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) = endpoint (halfPhase u θ.toReal w, t)) : 𝒯 (P, (w, t)) = (x, f (x.re, x.im)) :=
    (tb2 _ _ ((max_le hw ht : ‖((w, t) : ℂ × ℝ)‖ ≤ 7 * Real.sqrt τ).trans_lt (by linarith))).2.symm.trans (half_place_tube (by linarith) e)
  -- the base points over the cut
  have y00 : y₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  let x₀ := R • dir y₀
  have ncut {y : ℂ} (hy : y ≠ 0) : ‖R • dir y‖ = R := by rw [norm_smul, norm_dir hy, mul_one, Real.norm_of_nonneg R0.le]
  have cre {y : ℂ} (hy : 0 ≤ y.re) : 0 ≤ (R • dir y).re := by
    change 0 ≤ (R • (‖y‖⁻¹ • y)).re
    rw [Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    positivity
  obtain ⟨T, cTf, ev⟩ := prof F₀ hF₀ sign hsg x₀ (cre re0) (by rw [ncut y00]; linarith) (by rw [ncut y00]; linarith) j
  obtain ⟨Z₀, ⟨f₀, Φ₀, ξ₀, H₀, pf₀, -, form₀, move₀, cut₀, pt₀, -⟩, -⟩ := chart _ _ ⟨⟨F₀, z₀, hF₀', hz₀, rfl⟩, rfl⟩ h₀ j (B₀ j) (gap₀ j) (data₀ j) sign hsg
  change ∀ y : ℂ, y ≠ 0 → Φ₀ y = y + cutBump (‖y‖ / R) • (Φ₀ (R • dir y) - R • dir y) at form₀
  change ∀ y : ℂ, 0 ≤ y.re → 0 ≤ (Φ₀ y).re ∧ ‖Φ₀ y - y‖ ≤ C₁ * τ at move₀
  change ∀ x : ℂ, 0 ≤ x.re → ‖x‖ = R → _ at cut₀
  change ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 0 ≤ (y + ξ₀ y).re ∧ ‖ξ₀ y‖ ≤ C₁ * τ ∧ |H₀ y| ≤ C₁ * (τ * |Real.log τ|) ∧ _ at pt₀
  obtain ⟨c1, c2⟩ := sizes C₁ hC₁ (by linarith)
  obtain ⟨c3, c4⟩ := sizes C hC (by linarith)
  have cutring {Φ : ℂ → ℂ} {x : ℂ} {t : ℝ} (hx : ‖x‖ = R) (h : ‖Φ x - x‖ ≤ t) (h2 : t ≤ R / 200) : 13 / 20 * R < ‖Φ x‖ ∧ ‖Φ x‖ < 37 / 20 * R := by
    have a1 := norm_sub_norm_le (Φ x) x
    have a2 := norm_sub_norm_le x (Φ x)
    rw [norm_sub_rev] at a2
    constructor <;> linarith
  let v₀ : ℂ × ℝ := (Φ₀ x₀, H₀ (Φ₀ x₀))
  obtain ⟨k1, k2⟩ := cutring (ncut y00) (move₀ x₀ (cre re0)).2 c1
  have hv₀ : |v₀.2| ≤ Real.sqrt τ := (pt₀ _ (move₀ x₀ (cre re0)).1 k1 k2).2.2.1.trans c2
  have nv₀ : ‖v₀‖ ≤ 7 * Real.sqrt τ := max_le (by change ‖Φ₀ x₀‖ ≤ _; linarith) (by change |v₀.2| ≤ _; linarith)
  have e₀ : 𝒯 (L F₀, v₀) = (x₀, f₀ (x₀.re, x₀.im)) := ringpt (by rw [ncut y00]; linarith) (by linarith) (by linarith) (cut₀ x₀ (cre re0) (ncut y00))
  have rv₀ : 0 ≤ v₀.1.re := (move₀ x₀ (cre re0)).1
  have lv₀ : ‖v₀‖ < r := nv₀.trans_lt (by linarith)
  have ev₀ : f₀ (x₀.re, x₀.im) = T (L F₀, x₀) := (ev.self_of_nhdsWithin ⟨hF₀, cre re0⟩) z₀ hz₀ _ h₀ _ _ _ _ (data₀ j) f₀ pf₀
  obtain ⟨Yf, cY, solY⟩ := exists_base_function (D := {v : ℂ × ℝ | 0 ≤ v.1.re ∧ ‖v‖ < r}) ((cT (L F₀) _ lv₀).of_le (by simp)) (tb3 v₀ rv₀ lv₀) cTf (e₀.trans (by rw [ev₀]))
    fun _ v hv => lower v v₀ hv.1 rv₀ hv.2 lv₀
  have cL (y : ℂ) : ContinuousWithinAt (fun v : IndependentDoublingForces γ b × ℂ => L v.1) (closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}) (F₀, y) :=
    ContinuousWithinAt.comp (g := L) (f := fun v : IndependentDoublingForces γ b × ℂ => v.1) (t := closedBall 0 (d ^ 2)) (cont F₀ hF₀) continuousWithinAt_fst fun v hv => hv.1
  have base : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, x₀), ∀ v : ℂ × ℝ, 0 ≤ v.1.re → ‖v‖ ≤ 7 * Real.sqrt τ → 𝒯 (L y.1, v) = (y.2, T (L y.1, y.2)) → v.1 = Yf (L y.1, y.2) := by
    have cx : ContinuousWithinAt (fun y : IndependentDoublingForces γ b × ℂ => (L y.1, y.2)) (closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}) (F₀, x₀) := (cL x₀).prodMk continuousWithinAt_snd
    exact (cx.tendsto.eventually solY).mono fun y h v hv0 hv e => h v ⟨hv0, hv.trans_lt (by linarith)⟩ e
  -- the collar map
  let Φf : LiftedData (ZMod γ) (ZMod b) × ℂ → ℂ := fun y => y.2 + cutBump (‖y.2‖ / R) • (Yf (y.1, R • dir y.2) - R • dir y.2)
  have cn : ContDiffAt ℝ 6 (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => ‖y.2‖) (L F₀, y₀) := contDiffAt_snd.norm ℝ y00
  have cd : ContDiffAt ℝ 6 (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => R • dir y.2) (L F₀, y₀) := by
    have h : ContDiffAt ℝ 6 (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => ‖y.2‖⁻¹ • y.2) (L F₀, y₀) := (cn.inv (norm_ne_zero_iff.mpr y00)).smul contDiffAt_snd
    exact h.const_smul R
  have cΦ : ContDiffAt ℝ 6 Φf (L F₀, y₀) := contDiffAt_snd.add ((cutBump.contDiff.contDiffAt.comp _ (cn.div_const R)).smul
    ((ContDiffAt.comp (L F₀, y₀) (g := Yf) (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => (y.1, R • dir y.2)) cY (contDiffAt_fst.prodMk cd)).sub cd))
  have c0 : ContinuousAt (fun y : ℂ => R • dir y) y₀ := by
    have : ContinuousAt (fun y : ℂ => ‖y‖⁻¹ • y) y₀ := (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr y00)).smul continuousAt_id
    exact this.const_smul R
  have toCut : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => (y.1, R • dir y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, y₀)) (𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, x₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuousAt_fst (p := (F₀, y₀))).prodMk (ContinuousAt.comp (g := fun y : ℂ => R • dir y) (f := fun y : IndependentDoublingForces γ b × ℂ => y.2) c0 continuousAt_snd)).continuousWithinAt.tendsto,
      eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1, cre hy.2⟩⟩
  have ne0 : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, y₀), y.2 ≠ 0 :=
    ((continuousAt_snd (p := (F₀, y₀))).eventually_ne y00).filter_mono nhdsWithin_le_nhds
  have collar : ∀ᶠ y : IndependentDoublingForces γ b × ℂ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, y₀), ∀ C' : ℝ, 0 < C' → C' ≤ C + C₁ →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 → let A := ForceBallField.referenceData γ b d z
        ∀ (r : ℝ) (h : collarAtlas A τ d r) (α K : ℝ) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ), forcedHalfData A τ d α K j B gap → ∀ (f : ℝ × ℝ → ℝ) (Φ : ℂ → ℂ) (H : ℂ → ℝ), IsHalfProfile h j B gap sign f →
          (∀ y : ℂ, y ≠ 0 → Φ y = y + cutBump (‖y‖ / R) • (Φ (R • dir y) - R • dir y)) → (∀ y : ℂ, 0 ≤ y.re → 0 ≤ (Φ y).re ∧ ‖Φ y - y‖ ≤ C' * τ) →
          (∀ x : ℂ, 0 ≤ x.re → ‖x‖ = R → halfFrame u (A.boundaryAngle j) (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) = endpoint (halfPhase u (Real.Angle.toReal (A.boundaryAngle j)) (Φ x), H (Φ x))) →
          (∀ y : ℂ, 0 ≤ y.re → 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → |H y| ≤ C' * (τ * |Real.log τ|)) → Φ y.2 = Φf (L y.1, y.2) := by
    filter_upwards [toCut.eventually base, toCut.eventually ev, ne0, eventually_mem_nhdsWithin] with y h1 h2 h3 hy C' p1 p2 z hz _ r' hg α K B gap data f Φ H hf form move cut bH
    have r2 := cre (show 0 ≤ y.2.re from hy.2)
    obtain ⟨m1, m2⟩ := sizes C' p1 p2
    obtain ⟨k1, k2⟩ := cutring (ncut h3) (move _ r2).2 m1
    have b1 := (bH _ (move _ r2).1 k1 k2).trans m2
    have pt := ringpt (P := L y.1) (by rw [ncut h3]; linarith) (by linarith) (by linarith) (cut _ r2 (ncut h3))
    rw [h2 z hz r' hg α K B gap data f hf] at pt
    have := h1 (Φ (R • dir y.2), H (Φ (R • dir y.2))) (move _ r2).1 (max_le (by change ‖Φ (R • dir y.2)‖ ≤ _; linarith) (by change |_| ≤ _; linarith)) pt
    rw [form _ h3]
    change _ = y.2 + cutBump (‖y.2‖ / R) • (Yf (L y.1, R • dir y.2) - R • dir y.2)
    rw [← this]
  -- the height at the image of `y₀`
  let w₀ := Φf (L F₀, y₀)
  have ew : Φ₀ y₀ = w₀ := (collar.self_of_nhdsWithin ⟨hF₀, re0⟩) C₁ hC₁ (by linarith) z₀ hz₀ _ h₀ _ _ _ _ (data₀ j) f₀ Φ₀ H₀ pf₀ form₀ move₀ cut₀ fun y y0 y1 y2 => (pt₀ y y0 y1 y2).2.2.1
  have w0 : 0 ≤ w₀.re := by rw [← ew]; exact (move₀ y₀ re0).1
  have w1 : 7 / 10 * R < ‖w₀‖ := by
    have a := norm_sub_norm_le y₀ (Φ₀ y₀)
    rw [norm_sub_rev, ew] at a
    have b := (move₀ y₀ re0).2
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
      have b := (move₀ y₀ re0).2
      rw [ew] at a b
      linarith
  obtain ⟨Xf, Sf, -, cS, sol⟩ := height F₀ hF₀ sign hsg w₀ w0 w1 w2 j
  have cSΦ : ContDiffAt ℝ 6 (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => Sf (y.1, Φf y)) (L F₀, y₀) :=
    ContDiffAt.comp (L F₀, y₀) (g := Sf) (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => (y.1, Φf y)) cS (contDiffAt_fst.prodMk cΦ)
  have nw₀ : ‖((w₀, Sf (L F₀, w₀)) : ℂ × ℝ)‖ < r := by
    obtain ⟨a0, a1, a2, a3⟩ := pt₀ w₀ w0 (by linarith) (by linarith)
    have b1 := a2.trans c2
    obtain ⟨-, eH⟩ := (sol.self_of_nhdsWithin ⟨hF₀, w0⟩) z₀ hz₀ _ h₀ _ _ _ _ (data₀ j) f₀ pf₀ (w₀ + ξ₀ w₀) (H₀ w₀) a0 (by rw [add_sub_cancel_left]; exact a1.trans c1) (by linarith)
      (half_place_tube (by have := norm_add_le w₀ (ξ₀ w₀); linarith) a3)
    rw [← eH]
    exact (max_le (by change ‖w₀‖ ≤ 7 * Real.sqrt τ; linarith) (by change |H₀ w₀| ≤ 7 * Real.sqrt τ; linarith) : ‖((w₀, H₀ w₀) : ℂ × ℝ)‖ ≤ 7 * Real.sqrt τ).trans_lt (by linarith)
  have cE : ContDiffAt ℝ 6 (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => endpoint (halfPhase u 0 (Φf y), Sf (y.1, Φf y))) (L F₀, y₀) :=
    ContDiffAt.comp (L F₀, y₀) (g := fun v : ℂ × ℝ => endpoint (halfPhase u 0 v.1, v.2)) (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => (Φf y, Sf (y.1, Φf y))) ((tb1 _ nw₀).2.of_le (by simp)) (cΦ.prodMk cSΦ)
  have cA : ContDiffAt ℝ 6 (fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => y.1.2.1 j) (L F₀, y₀) := by fun_prop
  refine ⟨fun y => turn (y.1.2.1 j) (endpoint (halfPhase u 0 (Φf y), Sf (y.1, Φf y))), ContDiffAt.comp (L F₀, y₀) (g := fun v : ℝ × ExteriorAmbient => turn v.1 v.2)
    (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℂ => (y.1.2.1 j, endpoint (halfPhase u 0 (Φf y), Sf (y.1, Φf y)))) (turn_smooth.contDiffAt.of_le (by simp)) (cA.prodMk cE), ?_⟩
  have cw : ContinuousWithinAt (fun y : IndependentDoublingForces γ b × ℂ => Φf (L y.1, y.2)) (closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}) (F₀, y₀) :=
    ContinuousAt.comp_continuousWithinAt (g := Φf) (f := fun y : IndependentDoublingForces γ b × ℂ => (L y.1, y.2)) cΦ.continuousAt ((cL y₀).prodMk continuousWithinAt_snd)
  have toW : Tendsto (fun y : IndependentDoublingForces γ b × ℂ => (y.1, Φf (L y.1, y.2))) (𝓝[closedBall 0 (d ^ 2) ×ˢ {x | 0 ≤ x.re}] (F₀, y₀)) (𝓝 (F₀, w₀)) := (continuousWithinAt_fst.prodMk cw).tendsto
  filter_upwards [collar, toW.eventually (eventually_nhdsWithin_iff.mp sol), cw.norm.tendsto.eventually (lt_mem_nhds w1), cw.norm.tendsto.eventually (gt_mem_nhds w2), eventually_mem_nhdsWithin]
    with y h1 h2 h3 h4 hy z hz _ r' hg α K B gap data Z hZ
  obtain ⟨f, Φ, ξ, H, hf, eZ, form, move, cut, pt, -⟩ := hZ
  change ∀ y : ℂ, y ≠ 0 → Φ y = y + cutBump (‖y‖ / R) • (Φ (R • dir y) - R • dir y) at form
  change ∀ y : ℂ, 0 ≤ y.re → 0 ≤ (Φ y).re ∧ ‖Φ y - y‖ ≤ C * τ at move
  change ∀ x : ℂ, 0 ≤ x.re → ‖x‖ = R → _ at cut
  change ∀ y : ℂ, 0 ≤ y.re → 13 / 20 * R < ‖y‖ → ‖y‖ < 37 / 20 * R → 0 ≤ (y + ξ y).re ∧ ‖ξ y‖ ≤ C * τ ∧ |H y| ≤ C * (τ * |Real.log τ|) ∧ _ at pt
  have eΦ := h1 C hC (by linarith) z hz r' hg α K B gap data f Φ H hf form move cut fun y y0 y1 y2 => (pt y y0 y1 y2).2.2.1
  have q0 := (move y.2 hy.2).1
  rw [eΦ] at q0
  set w := Φf (L y.1, y.2) with hw
  obtain ⟨a0, a1, a2, a3⟩ := pt w q0 (by linarith) (by linarith)
  have b1 := a2.trans c4
  obtain ⟨-, eH⟩ := h2 ⟨hy.1, q0⟩ z hz r' hg α K B gap data f hf (w + ξ w) (H w) a0 (by rw [add_sub_cancel_left]; exact a1.trans c3) (by linarith)
    (half_place_tube (by have := norm_add_le w (ξ w); linarith) a3)
  rw [eZ y.2 hy.2, eΦ]
  refine (tb2 _ (w, H w) ((max_le (by change ‖w‖ ≤ 7 * Real.sqrt τ; linarith) (by change |H w| ≤ 7 * Real.sqrt τ; linarith) : ‖((w, H w) : ℂ × ℝ)‖ ≤ 7 * Real.sqrt τ).trans_lt (by linarith))).1.trans ?_
  have ang : ((Real.Angle.toReal ((ForceBallField.referenceData γ b d z).boundaryAngle j) : ℝ) : Real.Angle) = (((L y.1).2.1 j : ℝ) : Real.Angle) :=
    (Real.Angle.coe_toReal _).trans ((referenceLift_isLift γ b hz).boundary j)
  rw [eH]
  unfold turn
  rw [ang]


end Steklov.Realization.Analytic
