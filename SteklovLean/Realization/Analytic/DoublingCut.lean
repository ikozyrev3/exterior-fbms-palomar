module

public import SteklovLean.Realization.Analytic.CutHeight
public import SteklovLean.Realization.Analytic.DoublingFamily
public import SteklovLean.Realization.Analytic.FullTube
public import SteklovLean.Realization.Finite.EdgeNeumannGap
public import SteklovLean.Realization.Finite.StackCollarChart

@[expose] public section

/-! **prop:operator, the cuts of the actual doubling.** The plateau cuts `|x| = (5/2) √τ` of all bridges of the doubling are identified with the round cuts of the base
by diffeomorphisms of the collar whose relative scaled size is `C √τ`, uniformly for forces `|F| ≤ d²`. At the half centres the edge and its transverse normal line
are preserved exactly. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeCurvature
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ

/-- **The identification of a cut.** `P` is the marked conformal coordinate of the normal projection to the base, `h e` the height of the cut over `R e`. The map
`z ↦ z + χ(|z|/R) (P(R e, h e) - R e)`, `e = z/|z|`, takes the circle `|z| = R` to the projection of the actual cut, is the identity off the collar, is
bi-Lipschitz, and differs from the identity at the scale `R` by `ε` with four derivatives; at a half centre it preserves the edge and its normal line. -/
def CutIdentified (half : Bool) (χ : ℝ → ℝ) (R ε : ℝ) (P : ℂ × ℝ → ℂ) (h : ℂ → ℝ) : Prop :=
  let Φ := collarMap χ R (cutShift P R h)
  BijOn Φ (side half) (side half) ∧ (∀ e ∈ side half, ‖e‖ = 1 → Φ (R • e) = P (R • e, h e)) ∧
  (∀ z, ¬ (2 / 3 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * R) → Φ z = z) ∧
  (∀ z ∈ side half, ∀ w ∈ side half, 1 / 2 * ‖z - w‖ ≤ ‖Φ z - Φ w‖ ∧ ‖Φ z - Φ w‖ ≤ 3 / 2 * ‖z - w‖) ∧
  ContDiffOn ℝ 4 (fun w => R⁻¹ • Φ (R • w) - w) (side half) ∧
  (∀ j ≤ 4, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side half) w‖ ≤ ε) ∧
  (half = true → BijOn Φ {z | z.re = 0} {z | z.re = 0} ∧ ∀ z : ℂ, z.re = 0 → (fderivWithin ℝ Φ (side true) z 1).im = 0)

/-- The edge condition of the interpolated graph in the complex coordinate. -/
theorem edge_transfer {f : Plane → ℝ} {y : ℝ} (hf : edgeNeumann f y) :
    DifferentiableWithinAt ℝ (pull f) (side true) ⟨0, y⟩ ∧ fderivWithin ℝ (pull f) (side true) ⟨0, y⟩ 1 = 0 := by
  obtain ⟨G, sG, e, d⟩ := hf
  let L : ℂ →L[ℝ] Plane := Complex.equivRealProdCLM
  have hL : L ⟨0, y⟩ = (0, y) := rfl
  have t : Tendsto L (𝓝[side true] ⟨0, y⟩) (𝓝[halfPlane] (0, y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [← hL]; exact L.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using (show 0 ≤ z.re from hz)⟩
  have ev : pull f =ᶠ[𝓝[side true] ⟨0, y⟩] G ∘ L := t.eventually e
  have m : (⟨0, y⟩ : ℂ) ∈ side true := le_refl (0 : ℝ)
  have h1 : HasFDerivAt (G ∘ L) ((fderiv ℝ G (0, y)).comp L) ⟨0, y⟩ :=
    HasFDerivAt.comp (⟨0, y⟩ : ℂ) (by rw [hL]; exact (sG.differentiableAt (by simp)).hasFDerivAt) L.hasFDerivAt
  have h2 : HasFDerivWithinAt (pull f) ((fderiv ℝ G (0, y)).comp L) (side true) ⟨0, y⟩ := h1.hasFDerivWithinAt.congr_of_eventuallyEq ev (ev.self_of_nhdsWithin m)
  refine ⟨h2.differentiableWithinAt, ?_⟩
  rw [h2.fderivWithin (side_unique true _ m)]
  change fderiv ℝ G (0, y) ((1 : ℂ).re, (1 : ℂ).im) = 0
  rw [Complex.one_re, Complex.one_im]
  exact d

/-- **The plateau of a half centre of the doubling satisfies the edge condition.** -/
theorem doubling_plateau_neumann (I J : Type) [Fintype I] [Fintype J] : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < 1 / 2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε →
    ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J, (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      separateShells A τ → ∀ (α K : ℝ) (j : J) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v → ∀ (sign y : ℝ), Real.sqrt τ < |y| → |y| < 4 * Real.sqrt τ →
        edgeNeumann (fun x => uncurry B x + sign * gapPlane v x) y := by
  obtain ⟨ε₁, hε₁, middle⟩ := markedGraph_neumann
  obtain ⟨ε₂, hε₂, gapN⟩ := gap_neumann (U := I) (V := J)
  obtain ⟨ε₃, hε₃, reg⟩ := doubling_gap_regular (U := I) (V := J)
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun d hd hd1 τ ht hτ A hp hsep α K j B v hdata sign y y₁ y₂ => ?_⟩
  obtain ⟨s₁, s₂⟩ := le_min_iff.mp hτ
  obtain ⟨s₂, s₃⟩ := le_min_iff.mp s₂
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟨_, mk⟩, _⟩, gap⟩ := hdata
  have fy : flatRadius (0, y) = |y| := by
    unfold flatRadius articlePregluingRadiusSq
    rw [show ((0 : ℝ), y).1 ^ 2 + ((0 : ℝ), y).2 ^ 2 = y ^ 2 by simp, Real.sqrt_sq_eq_abs]
  have nb := halfCollar_mem hρ (x := (0, y)) (by rwa [fy]) (by rwa [fy])
  have m : ((0, y) : Plane) ∈ halfCollar (Real.sqrt τ) := mem_of_mem_nhdsWithin (le_refl (0 : ℝ)) nb
  obtain ⟨Q, sQ, eQ⟩ := reg d hd hd1 τ ht s₃ A hp hsep j _ v gap _ m
  have eQ' : gapPlane v =ᶠ[𝓝[halfPlane] ((0, y) : Plane)] Q := eQ.filter_mono (nhdsWithin_le_iff.mpr nb)
  have sQ' : ContDiffAt ℝ 2 Q (0, y) := sQ.of_le (by norm_num)
  have ng := gapN d hd hd1.le A hρ s₂ hsep j mk (fun x hx => by
    obtain ⟨_, w', a₁, a₂, a₃, _, a₄⟩ := gap x hx
    exact ⟨w', a₁, a₂, a₃, a₄⟩) y y₁ y₂ sQ' eQ'
  obtain ⟨_, _, _, _, sP⟩ := mk (0, y) (by simpa [Prod.norm_def] using y₂.le)
  have nB : edgeNeumann (uncurry B) y := ⟨_, sP.of_le (by simp), EventuallyEq.rfl, middle d hd hd1.le (A.boundaryAngle j) hρ s₁ mk y y₂⟩
  exact nB.add ((edgeNeumann.const sign).mul ⟨Q, sQ', eQ', ng⟩)

theorem split_point {f : Plane → ℝ} {W : ExteriorAmbient} {w : ℂ} {h : ℝ} (e : chartSplit W = (w, h)) (hf : f (w.re, w.im) = h) :
    articlePregluingVerticalGraphPoint f (w.re, w.im) = W := by
  have e1 : (⟨W.ofLp 0, W.ofLp 1⟩ : ℂ) = w := congrArg Prod.fst e
  have e2 : W.ofLp 2 = h := congrArg Prod.snd e
  exact graphPoint_ext (congrArg Complex.re e1) (congrArg Complex.im e1) (e2.trans hf.symm)

/-- A point of the chart of a half centre, placed by the frame of the construction, on the auxiliary normal through a point of the catenoid. -/
theorem halfTube_space {c : ℝ} {θ : Real.Angle} {f : Plane → ℝ} {w p : ℂ} {s : ℝ} (hw : w ≠ 0) (h : halfTube c θ.toReal (p, s) = (w, f (w.re, w.im))) :
    halfFrame c θ (sphereChart (articlePregluingVerticalGraphPoint f (w.re, w.im))) = endpoint (halfPhase c θ.toReal p, s) := by
  let Z := endpoint (halfPhase c θ.toReal p, s)
  let Y := (halfFrame c θ).symm Z
  have hY : chartSplit (sphereChartInverse Y) = (w, f (w.re, w.im)) := h
  have ne : Y + sphereChartXAxis ≠ 0 := by
    intro h0
    have : sphereChartInverse Y = 0 := by simp [sphereChartInverse, h0]
    rw [this, map_zero] at hY
    exact hw (congrArg Prod.fst hY).symm
  rw [split_point hY rfl, sphereChart_rightInverse Y ne]
  exact (halfFrame c θ).apply_symm_apply Z

/-- A point of the frame of a full centre, placed as in the construction, on the auxiliary normal through a point of the catenoid. -/
theorem fullTube_space {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (q : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)) {f : Plane → ℝ} {w p : ℂ} {s : ℝ}
    (h : fullTube hc hc1 q.1 (Real.Angle.toReal q.2) (p, s) = (w, f (w.re, w.im))) :
    fullPlace hc hc1 q (articlePregluingVerticalGraphPoint f (w.re, w.im)) =
      endpoint (normalPhase c (q.1 + p.re / annulusRadius c q.1, Real.Angle.toReal q.2 + p.im / annulusRadius c q.1), s) := by
  rw [split_point h rfl]
  have e : annulusCylinderPosition c q = annulusPosition c q.1 (Real.Angle.toReal q.2) := by
    have h := annulusCylinderPosition_coe c q.1 (Real.Angle.toReal q.2)
    rwa [show ((Real.Angle.toReal q.2 : ℝ) : AddCircle (2 * Real.pi)) = q.2 from Real.Angle.coe_toReal q.2] at h
  rw [fullPlace_apply, e]
  change _ + fullFrame hc hc1 q.1 (Real.Angle.toReal q.2) _ = _
  rw [(fullFrame hc hc1 q.1 (Real.Angle.toReal q.2)).apply_symm_apply, add_sub_cancel]

/-- The two middle graphs agree on the cut circle. -/
theorem cut_near {τ : ℝ} (hρ : 0 < Real.sqrt τ) {B B' : ℝ × ℝ → ℝ} (eB : EqOn B B' (closedBall 0 (4 * Real.sqrt τ))) (h : Bool) (e : ℂ) (he : e ∈ unitRing h) :
    pull B' ((5 / 2 * Real.sqrt τ) • dir e) = pull B ((5 / 2 * Real.sqrt τ) • dir e) := by
  refine (eB (mem_closedBall_zero_iff.mpr ?_)).symm
  have n : ‖(5 / 2 * Real.sqrt τ) • dir e‖ = 5 / 2 * Real.sqrt τ := by rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_dir (ring_ne he), mul_one]
  have : ‖((((5 / 2 * Real.sqrt τ) • dir e).re, ((5 / 2 * Real.sqrt τ) • dir e).im) : ℝ × ℝ)‖ ≤ ‖(5 / 2 * Real.sqrt τ) • dir e‖ := max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  refine this.trans ?_
  rw [n]; linarith

/-- The point over the cut circle and its size. -/
theorem cut_point {τ R : ℝ} (eR : R = 5 / 2 * Real.sqrt τ) (μ t : ℝ) (P : ℂ × ℝ → ℂ) (T : ℂ × ℝ → ℂ × ℝ) (b : Bool) (h : ℂ → ℝ) (jh : RingJets b 4 μ h) (R0 : 0 < R) (R1 : R ≤ t / 2) (μ1 : μ ≤ t / 2) (μ2 : μ ≤ Real.sqrt τ)
    (rt : ∀ y ∈ tube b t, ∃ s : ℝ, ‖(P y, s)‖ ≤ 2 * ‖y‖ ∧ T (P y, s) = y) (e : ℂ) (he : e ∈ side b) (n1 : ‖e‖ = 1) :
    ∃ s : ℝ, |s| ≤ 7 * Real.sqrt τ ∧ T (P (R • e, h e), s) = (R • e, h e) := by
  have er : e ∈ unitRing b := ⟨he, by rw [n1]; norm_num, by rw [n1]; norm_num⟩
  have h0 := jh.2 0 (by norm_num) e er
  rw [norm_iteratedFDerivWithin_zero] at h0
  have nR : ‖R • e‖ = R := by rw [norm_smul, Real.norm_of_nonneg R0.le, n1, mul_one]
  have ny : ‖(R • e, h e)‖ ≤ max R μ := max_le_max nR.le h0
  have t0 : 0 < t := by linarith
  have m : (R • e, h e) ∈ tube b t := ⟨⟨by rw [Complex.real_smul]; exact side_smul R0.le he, mem_univ _⟩,
    mem_ball_zero_iff.mpr (ny.trans_lt (max_lt (by linarith) (by linarith)))⟩
  obtain ⟨s, s1, s2⟩ := rt _ m
  refine ⟨s, ?_, s2⟩
  have := (norm_snd_le (P (R • e, h e), s)).trans (s1.trans (mul_le_mul_of_nonneg_left (ny.trans (max_le (show R ≤ 7 / 2 * Real.sqrt τ by rw [eR]; linarith [Real.sqrt_nonneg τ])
    (by linarith))) zero_le_two))
  calc |s| ≤ _ := this
    _ = _ := by ring

/-- **The cuts at the half centres**, for every family of doublings. The point of the plateau over `R e`, placed in space as in the construction, lies on the auxiliary normal through the
point of the base with marked conformal coordinate `Φ (R e)`, at a distance at most `7 √τ` from it. -/
theorem half_cuts_family {U W : Type} [Fintype U] [Fintype W] {G : ℝ} {P : DoublingDataFamily U W} (S : DoublingFamily G P) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) {α K' : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ r₂ C : ℝ, 0 < r₂ ∧ 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, P d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      0 < u ∧ u < 1 ∧
      ∀ (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ sign : ℝ, |sign| = 1 →
        ∃ P : ℂ × ℝ → ℂ, (∀ x ∈ tube true r₂, P (halfTube u (Real.Angle.toReal (A.boundaryAngle j)) x) = x.1) ∧
          let h := fun e => pull (uncurry B) (R • dir e) + sign * v (R • dir e)
          CutIdentified true χ R (C * Real.sqrt τ) P h ∧
          ∀ e ∈ side true, ‖e‖ = 1 → ∃ s : ℝ, |s| ≤ 7 * Real.sqrt τ ∧
            halfFrame u (A.boundaryAngle j) (sphereChart (articlePregluingVerticalGraphPoint (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v))
              ((R • e).re, (R • e).im))) = endpoint (halfPhase u (Real.Angle.toReal (A.boundaryAngle j)) (collarMap χ R (cutShift P R h) (R • e)), s) := by
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, half⟩ := doubling_half_data ha ha1
  obtain ⟨e₃, he₃, neu⟩ := doubling_plateau_neumann U W
  let N := max 1 (max K₂ (max K' (28 * K')))
  have n0' : max K₂ (max K' (28 * K')) ≤ N := le_max_right _ _
  have n3 : K₂ ≤ N := (le_max_left _ _).trans n0'
  have n4 : K' ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans n0'
  have n4' : 28 * K' ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans n0'
  have N1 : 1 ≤ N := le_max_left _ _
  obtain ⟨M₂, m₂, hh⟩ := plateau_circle true (α := α) N1 hr₂
  let Kc : Set (ℝ × ℝ) := Icc (1 / 2) (3 / 4) ×ˢ Icc (-Real.pi) Real.pi
  obtain ⟨t₂, ρ₂, C₂, Ph, ht₂, hρ₂, hC₂, eP, ch⟩ := half_cut_uniform hχ hs h1 (n := 4) (by norm_num) (K := Kc) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
  have gp := S.pos
  refine ⟨t₂, 3 * C₂, by positivity, by positivity, ?_⟩
  filter_upwards [S.waist, S.above, S.shells, waist_eventually gp hh, waist_eventually gp (cut_sizes m₂ (lt_min hρ₂ (half_pos ht₂))),
    waist_eventually gp (root_log_small (show 0 < min e₂ e₃ by positivity)), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d waist above shells hh sh small hd hd1 A v₀ hA u τ R
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have hsep := shells A v₀ hA
  obtain ⟨sm₂, sm₃⟩ := le_min_iff.mp (small _ hv).1
  have huI : u ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have u2 : 1 / 2 ≤ u := realizationCriticalParameter_ge_half hd1.le
  have u3 : u ≤ 3 / 4 := by
    have : u ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have C2 : C₂ * (3 * Real.sqrt τ) ≤ 3 * C₂ * Real.sqrt τ := le_of_eq (by ring)
  refine ⟨huI.1, huI.2, ?_⟩
  intro j B v hdata sign hsg
  obtain ⟨B', k, eB, mid, _⟩ := half d hd hd1.le τ ht sm₂ A hp K' j B v hdata
  have nn := neu d hd hd1 τ ht sm₃ A hp hsep α K' j B v hdata sign
  obtain ⟨hp', hτa, haτ, hβ, _, _, _, _, _, hgap, _⟩ := hdata
  have K0 : 0 ≤ K' := by by_contra h; nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) ht]
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht K0 hp' ha ha1 hgap
  have jets := hh _ hv _ 0 _ sign k 0 _ B' v hp' (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
    (by rw [abs_zero, zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le)) hsg
    (middleGraph_mono n3 mid) mQ (nQ.trans (mul_le_mul_of_nonneg_right n4' (by positivity)))
  have cg (e : ℂ) (he : e ∈ unitRing true) : pull (uncurry B) (R • dir e) + sign * v (R • dir e) = pull B' (R • dir e) + sign * v (R • dir e) := by
    rw [show pull B' (R • dir e) = pull (uncurry B) (R • dir e) from cut_near hρ eB true e he]
  obtain ⟨q1, q2', q3, q4', q5', q6, q7⟩ := sh _ hv
  obtain ⟨q2, r2⟩ := le_min_iff.mp q2'
  obtain ⟨q4, r4⟩ := le_min_iff.mp q4'
  have q5 := q5'.trans (mul_le_mul_of_nonneg_right (min_le_left ρ₂ (t₂ / 2)) q1.le)
  let p : ℝ × ℝ := (u, Real.Angle.toReal (A.boundaryAngle j))
  have hpK : p ∈ Kc := ⟨⟨u2, u3⟩, ⟨(Real.Angle.neg_pi_lt_toReal (A.boundaryAngle j)).le, Real.Angle.toReal_le_pi (A.boundaryAngle j)⟩⟩
  refine ⟨Ph p, fun x hx => (eP p hpK).1 x ⟨hx.1, hx.2⟩, ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ch p hpK R _ (fun e => pull (uncurry B) (R • dir e) + sign * v (R • dir e)) q1 q2 q3 q4 q5 (jets.1.congr cg)
    (fun j hj e he => by rw [iteratedFDerivWithin_congr cg he]; exact jets.2 j hj e he) (fun e n1 h0 => by
      have e2 : R • e = ⟨0, R * e.im⟩ := Complex.ext (by rw [Complex.smul_re, h0, smul_zero]) (by rw [Complex.smul_im, smul_eq_mul])
      have ni : |e.im| = 1 := by
        have h := Complex.sq_norm e
        rw [n1, Complex.normSq_apply, h0] at h
        exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; linarith)
      have ab : |R * e.im| = R := by rw [abs_mul, ni, mul_one]; exact abs_of_pos q1
      obtain ⟨g1, g2⟩ := edge_transfer (nn (R * e.im) (by rw [ab]; simp only [R]; linarith) (by rw [ab]; simp only [R]; linarith))
      rw [← e2] at g1 g2
      exact ray_neumann n1 h0 g1 q1.le g2)
  let h : ℂ → ℝ := fun e => pull (uncurry B) (R • dir e) + sign * v (R • dir e)
  have jh : RingJets true 4 _ h := ⟨jets.1.congr cg, fun j hj e he => by rw [iteratedFDerivWithin_congr cg he]; exact jets.2 j hj e he⟩
  refine ⟨⟨a1, a2, a3, a4, a5, fun j hj w hw => (a6 j hj w hw).trans ((mul_le_mul_of_nonneg_left q6 hC₂).trans C2), fun _ => ⟨a7, a8⟩⟩, fun e he n1 => ?_⟩
  obtain ⟨s, s1, s2⟩ := cut_point rfl _ t₂ (Ph p) _ true h jh q1 r2 r4 q7 (eP p hpK).2 e he n1
  refine ⟨s, s1, ?_⟩
  have de : dir e = e := by rw [dir, n1, inv_one, one_smul]
  have hh : h e = articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) ((R • e).re, (R • e).im) := by simp only [h, de]; rfl
  rw [hh] at s2
  refine halfTube_space (smul_ne_zero q1.ne' (norm_ne_zero_iff.mp (by rw [n1]; exact one_ne_zero))) ?_
  rw [a2 e he n1]
  change halfTube _ _ (Ph p (R • e, h e), s) = _
  rw [hh]
  exact s2

/-- **The cuts of the doubling**, uniformly for forces `|F| ≤ d²`: at every full and at every half centre and on both sides. The point of the plateau
over `R e`, placed in space as in the construction, lies on the auxiliary normal through the point of the base with marked conformal coordinate `Φ (R e)`, at a
distance at most `7 √τ` from it; so `Φ` carries the round cut of the base to the projection of the actual cut. -/
theorem doubling_cuts (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1)
    {α K K' : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ r₂ C : ℝ, 0 < r₂ ∧ 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∃ (hu : 0 < u) (hu1 : u < 1),
      (∀ (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ sign : ℝ, |sign| = 1 →
        ∃ P : ℂ × ℝ → ℂ, (∀ x ∈ tube false r₂, P (fullTube hu hu1 (A.fullPole i).val.1 (Real.Angle.toReal (A.fullPole i).val.2) x) = x.1) ∧
          let h := fun e => pull B (R • dir e) + sign * pull gap (R • dir e)
          CutIdentified false χ R (C * Real.sqrt τ) P h ∧
          ∀ e : ℂ, ‖e‖ = 1 → ∃ s : ℝ, |s| ≤ 7 * Real.sqrt τ ∧
            let q := (A.fullPole i).val
            let l := annulusRadius u q.1
            let p := collarMap χ R (cutShift P R h) (R • e)
            fullPlace hu hu1 q (articlePregluingVerticalGraphPoint (articlePregluingPlateauGraph sign B gap) ((R • e).re, (R • e).im)) =
              endpoint (normalPhase u (q.1 + p.re / l, Real.Angle.toReal q.2 + p.im / l), s)) ∧
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ sign : ℝ, |sign| = 1 →
        ∃ P : ℂ × ℝ → ℂ, (∀ x ∈ tube true r₂, P (halfTube u (Real.Angle.toReal (A.boundaryAngle j)) x) = x.1) ∧
          let h := fun e => pull (uncurry B) (R • dir e) + sign * v (R • dir e)
          CutIdentified true χ R (C * Real.sqrt τ) P h ∧
          ∀ e ∈ side true, ‖e‖ = 1 → ∃ s : ℝ, |s| ≤ 7 * Real.sqrt τ ∧
            halfFrame u (A.boundaryAngle j) (sphereChart (articlePregluingVerticalGraphPoint (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v))
              ((R • e).re, (R • e).im))) = endpoint (halfPhase u (Real.Angle.toReal (A.boundaryAngle j)) (collarMap χ R (cutShift P R h) (R • e)), s) := by
  obtain ⟨e₁, r₁, K₁, he₁, hr₁, hK₁, full⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨t₂, C₂, ht₂, hC₂, halves⟩ := half_cuts_family (matched_doublingFamily γ b) hχ hs h1 (K' := K') ha ha1
  let N := max 1 (max K₁ (max K (196 * K)))
  have n0 : max K₁ (max K (196 * K)) ≤ N := le_max_right _ _
  have n1 : K₁ ≤ N := (le_max_left _ _).trans n0
  have n2 : K ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans n0
  have n2' : 196 * K ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans n0
  have N1 : 1 ≤ N := le_max_left _ _
  obtain ⟨M₁, m₁, hf⟩ := plateau_circle false (α := α) N1 hr₁
  obtain ⟨t₁, ρ₁, C₁, ht₁, hρ₁, hC₁, cf⟩ := full_cut_uniform hχ hs h1 (n := 4) (by norm_num)
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨min t₁ t₂, 3 * max C₁ C₂, by positivity, by positivity, ?_⟩
  filter_upwards [full, win, matched_centres γ b, full_centres_far 1, waist_eventually gp hf, waist_eventually gp (cut_sizes m₁ (lt_min hρ₁ (half_pos ht₁))), halves,
    waist_eventually gp (root_log_small he₁), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d full win cen far hf sf halves small hd hd1 F hF z hz u A τ R
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hv, _, _, _, hp, _, _, _, _, _, _, hsep, _⟩ := win F hF z hz
  have sm₁ := (small _ hv).1
  have huI : u ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have u2 : 1 / 2 ≤ u := realizationCriticalParameter_ge_half hd1.le
  have u3 : u ≤ 3 / 4 := by
    have : u ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have near (B B' : ℝ × ℝ → ℝ) (eB : EqOn B B' (closedBall 0 (4 * Real.sqrt τ))) (h : Bool) (e : ℂ) (he : e ∈ unitRing h) : pull B' (R • dir e) = pull B (R • dir e) :=
    cut_near hρ eB h e he
  have C1 : C₁ * (3 * Real.sqrt τ) ≤ 3 * max C₁ C₂ * Real.sqrt τ := by
    have := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hρ.le; linarith
  have C2 : C₂ * Real.sqrt τ ≤ 3 * max C₁ C₂ * Real.sqrt τ :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_right C₁ C₂]) hρ.le
  refine ⟨huI.1, huI.2, ?_, ?_⟩
  · intro i B gap hdata sign hsg
    obtain ⟨B', k, eB, mid, _⟩ := full τ ht sm₁ A hp (cen F hF z hz) hsep K i B gap hdata
    obtain ⟨hp', haτ, hβ, _, _, _, _, _, _, hgap, _⟩ := hdata
    have K0 : 0 ≤ K := by by_contra h; nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) ht]
    obtain ⟨mQ, nQ⟩ := full_gap_ring ht K0 hp' ha ha1 hgap
    have jets := hf _ hv _ _ _ sign k 0 _ B' (pull gap) hp' (haτ.trans (mul_le_mul_of_nonneg_right n2 ht.le)) (hβ.trans (mul_le_mul_of_nonneg_right n2 hp'.le)) hsg
      (middleGraph_mono n1 mid) mQ (nQ.trans (mul_le_mul_of_nonneg_right n2' (by positivity)))
    have cg (e : ℂ) (he : e ∈ unitRing false) : pull B (R • dir e) + sign * pull gap (R • dir e) = pull B' (R • dir e) + sign * pull gap (R • dir e) := by
      rw [near B B' eB false e he]
    obtain ⟨q1, q2', q3, q4', q5', q6, q7⟩ := sf _ hv
    obtain ⟨q2, r2⟩ := le_min_iff.mp q2'
    obtain ⟨q4, r4⟩ := le_min_iff.mp q4'
    have q5 := q5'.trans (mul_le_mul_of_nonneg_right (min_le_left ρ₁ (t₁ / 2)) q1.le)
    obtain ⟨P, p1, p2⟩ := cf u huI.1 huI.2 (A.fullPole i).val.1 (Real.Angle.toReal (A.fullPole i).val.2) (far _ (cen F hF z hz i))
    let h : ℂ → ℝ := fun e => pull B (R • dir e) + sign * pull gap (R • dir e)
    have jh : RingJets false 4 _ h := ⟨jets.1.congr cg, fun j hj e he => by rw [iteratedFDerivWithin_congr cg he]; exact jets.2 j hj e he⟩
    refine ⟨P, fun x hx => p1.1 x ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := p2 R _ (fun e => pull B (R • dir e) + sign * pull gap (R • dir e)) q1 q2 q3 q4 q5 (jets.1.congr cg)
      (fun j hj e he => by rw [iteratedFDerivWithin_congr cg he]; exact jets.2 j hj e he)
    refine ⟨⟨a1, a2, a3, a4, a5, fun j hj w hw => (a6 j hj w hw).trans ((mul_le_mul_of_nonneg_left q6 hC₁).trans C1), fun h => absurd h (by simp)⟩, fun e n1 => ?_⟩
    · obtain ⟨s, s1, s2⟩ := cut_point rfl _ t₁ P _ false h jh q1 r2 r4 q7 p1.2 e (mem_univ _) n1
      refine ⟨s, s1, ?_⟩
      have de : dir e = e := by rw [dir, n1, inv_one, one_smul]
      have a2' := a2 e (mem_univ _) n1
      have he : h e = articlePregluingPlateauGraph sign B gap ((R • e).re, (R • e).im) := by simp only [h, de]; rfl
      rw [he] at s2
      refine fullTube_space huI.1 huI.2 _ ?_
      rw [a2']
      change fullTube _ _ _ _ (P (R • e, h e), s) = _
      rw [he]
      exact s2
  · intro j B v hdata sign hsg
    obtain ⟨-, -, H⟩ := halves _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    obtain ⟨P, p1, ⟨a1, a2, a3, a4, a5, a6, a7⟩, p2⟩ := H j B v hdata sign hsg
    exact ⟨P, fun x hx => p1 x ⟨hx.1, ball_subset_ball (min_le_right _ _) hx.2⟩, ⟨a1, a2, a3, a4, a5, fun j hj w hw => (a6 j hj w hw).trans C2, a7⟩, p2⟩


end Steklov.Realization.Analytic.Collar
