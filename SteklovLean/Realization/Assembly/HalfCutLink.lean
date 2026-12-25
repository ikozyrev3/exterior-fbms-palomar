module

public import SteklovLean.Realization.Assembly.CutMatching
public import SteklovLean.Realization.Assembly.CutOuter
public import SteklovLean.Realization.Assembly.FullCutLink
public import SteklovLean.Realization.Assembly.WideHalfCuts

@[expose] public section

/-! **The pieces near a closed half cut**, its end points on the sphere included. The covering comes from the chart of the sheet, which is a chart with edge also at the end points (`cutPoint_covers`); the neck is a graph near the cut, so `ringInverse` is a left inverse of its chart (`neck_left_inverse`).
`Wide.halfCut_link`: the data of the half cuts give `CutLink` at every point of the closed cut. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_b3cbbc5b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem ringInverse_ringC {a s : ℝ} (ha : 0 < a) (hs : |s| = 1) {v : Pl} (h1 : 0 ≤ s * v.1) (h2 : |v.2| ≤ Real.pi / 2) : ringInverse a s (ringC a v) = v := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have hp := Real.pi_pos
  have b := abs_le.mp h2
  apply Prod.ext
  · change s * Real.arcosh (‖ringC a v‖ / a) = v.1
    rw [norm_ringC ha, mul_div_cancel_left₀ _ ha.ne', ← Real.cosh_abs, show |v.1| = s * v.1 by rw [← abs_of_nonneg h1, abs_mul, hs, one_mul], Real.arcosh_cosh h1, ← mul_assoc, ss, one_mul]
  · change (ringC a v).arg = v.2
    rw [ringC_eq]
    push_cast
    have := Complex.arg_mul_cos_add_sin_mul_I (mul_pos ha (Real.cosh_pos v.1)) (θ := v.2) ⟨by linarith, by linarith⟩
    push_cast at this
    exact this

/-- **Near a half cut the neck is a graph**, on the closed strip and also a little beyond the cut; so its chart is injective there. -/
theorem neck_left_inverse {N : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a S s R ε : ℝ} {f : Pl → ℝ} {Ψ : ℂ → ℂ} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (ha : 0 < a) (hS : 0 < S) (hs : |s| = 1) (hR : 0 < R) (hR1 : R ≤ 1 / 2) (cut : a * Real.cosh S = R)
    (gr : HalfCutGraph N Z a S s (2 / 5 * R) ε (fun x => L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ) (φ : ℝ) :
    ∀ᶠ v in 𝓝 ((s * S, φ) : Pl), |v.2| ≤ Real.pi / 2 → ringInverse a s (planeProj (L.symm (N v))) = v := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have c1 : ContinuousAt (fun v : Pl => s * v.1) (s * S, φ) := by fun_prop
  have c2 : ContinuousAt (fun v : Pl => a * Real.cosh v.1) (s * S, φ) := by fun_prop
  have v1 : (fun v : Pl => s * v.1) (s * S, φ) = S := by change s * (s * S) = S; rw [← mul_assoc, ss, one_mul]
  have v2 : (fun v : Pl => a * Real.cosh v.1) (s * S, φ) = R := by change a * Real.cosh (s * S) = R; rw [← Real.cosh_abs, abs_mul, hs, one_mul, Real.cosh_abs, cut]
  filter_upwards [c1.eventually (lt_mem_nhds (show max 0 (S - 1 / 2) < _ by rw [v1]; exact max_lt hS (by linarith))), c2.eventually (lt_mem_nhds (show 2 * (2 / 5 * R) < _ by rw [v2]; linarith)), c2.eventually (gt_mem_nhds (show _ < 4 * (2 / 5 * R) by rw [v2]; linarith))]
    with v h1 h3 h4 h2
  have h0 := (le_max_left _ _).trans_lt h1
  have e : |v.1| = s * v.1 := by rw [← abs_of_pos h0, abs_mul, hs, one_mul]
  rw [gr.neck v h0 (by rw [e]; exact ((le_max_right _ _).trans_lt h1).le) h2 h3.le h4]
  have n : ‖ringC a v‖ < 1 := by rw [norm_ringC ha]; linarith
  have lt : (articlePregluingVerticalGraphPoint f ((ringC a v).re, (ringC a v).im)).ofLp 0 < 1 := by
    have : (articlePregluingVerticalGraphPoint f ((ringC a v).re, (ringC a v).im)).ofLp 0 = (ringC a v).re := by simp [articlePregluingVerticalGraphPoint]
    rw [this]; exact (Complex.re_le_norm _).trans_lt n
  have pr : planeProj (L.symm (L (sphereChart (articlePregluingVerticalGraphPoint f ((ringC a v).re, (ringC a v).im))))) = ringC a v := by
    change (⟨(chartPlane (L.symm _)).1, (chartPlane (L.symm _)).2⟩ : ℂ) = _
    rw [L.symm_apply_apply, (chartPlane_chart lt).1, articlePregluingVerticalGraphProjection_point]
  rw [pr]
  exact ringInverse_ringC ha hs h0.le h2

/-- The cut point map takes the closed strip to the side `t ≥ a` of the sheet. -/
theorem cutPoint_side {c θ R : ℝ} (hc : 0 < c) (hR : 0 < R) {x : Pl} (hx : |x.2| < Real.pi) : Real.artanh c ≤ (cutPoint c θ R x).1 ↔ |x.2| ≤ Real.pi / 2 := by
  have hp := Real.pi_pos
  have b := abs_lt.mp hx
  change Real.artanh c ≤ Real.artanh c + (polarPoint R x).re / c ↔ _
  rw [le_add_iff_nonneg_right, polarPoint_re, le_div_iff₀ hc, zero_mul, mul_nonneg_iff_of_pos_left hR, mul_nonneg_iff_of_pos_left (Real.exp_pos _)]
  refine ⟨fun h => ?_, fun h => Real.cos_nonneg_of_mem_Icc (abs_le.mp h)⟩
  by_contra q
  rw [← Real.cos_abs] at h
  exact absurd h (not_le.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.mp q) (by linarith)))

/-- **The covering at a cut point** passes from the chart of the sheet to the chart across the cut. -/
theorem cutPoint_covers {M : Set ExteriorAmbient} {X Zc : Pl → ExteriorAmbient} {c θ R φ : ℝ} (hc : 0 < c) (hR : 0 < R) (hφ : |φ| ≤ Real.pi / 2) (eq : ∀ᶠ x in 𝓝 ((0, φ) : Pl), X (cutPoint c θ R x) = Zc x)
    (cov : 𝓝[M] (X (cutPoint c θ R (0, φ))) ≤ map X (𝓝[{q | Real.artanh c ≤ q.1}] (cutPoint c θ R (0, φ)))) : 𝓝[M] (Zc (0, φ)) ≤ map Zc (𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl)) := by
  have hp := Real.pi_pos
  rw [← eq.self_of_nhds]
  refine cov.trans fun U hU => ?_
  have hU' : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| ≤ Real.pi / 2 → Zc x ∈ U := eventually_nhdsWithin_iff.mp hU
  have op : map (cutPoint c θ R) (𝓝 (0, φ)) = 𝓝 (cutPoint c θ R (0, φ)) :=
    ((cutPoint_contDiff (n := 1) c θ R).contDiffAt.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr fun w => planeJac_surjective (cutPoint_jacobian hc.ne' hR θ _) w)
  have near : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| < Real.pi := (by fun_prop : ContinuousAt (fun x : Pl => |x.2|) (0, φ)).eventually (gt_mem_nhds (by change |φ| < _; linarith))
  refine mem_map.mpr (eventually_nhdsWithin_iff.mpr ?_)
  rw [← op]
  refine eventually_map.mpr ?_
  filter_upwards [hU', near, eq] with x h1 h2 h3 h4
  rw [h3]
  exact h1 ((cutPoint_side hc hR h2).mp h4)

theorem closedOutside_closed (T : ReferenceSheet) (R : ℝ) : IsClosed (closedOutside T R) := by
  have e : closedOutside T R = {q : Pl | filledDoublingA T.d ≤ q.1} ∩ ⋂ j, {q | sheetHole R T.tF j ≤ holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q} := by
    ext q; simp only [closedOutside, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (isClosed_le continuous_const continuous_fst).inter (isClosed_iInter fun j => isClosed_le continuous_const (continuous_holeDist _ _))

/-- **The half cuts link the necks and the sheets**, at every point of the closed cut. -/
theorem Wide.halfCut_link : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (a S s R : ℝ), Wide.IsHalfCut T N X Z j θ L a S s R e₀ R₀ →
    ∀ M : Set ExteriorAmbient, (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = Y) → ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → (∃ r, 0 < r ∧ EdgeChart M (halfBox S) (0, 1) r N (s * S, φ)) →
      (∀ q ∈ closedOutside T R, ∃ r, 0 < r ∧ EdgeChart M {q | filledDoublingA T.d ≤ q.1} (1, 0) r X q) →
      CutLink M N X (cutChart R Z) (cutChange L a s R Z) (cutPoint (filledDoublingC T.d) (T.θH j) R) (halfBox S) (closedOutside T R) {x | |x.2| ≤ Real.pi / 2} (0, φ) := by
  obtain ⟨e₁, R₁, h1, h2, H⟩ := Wide.halfCut_change
  obtain ⟨e₂, R₂, h3, h4, K⟩ := Wide.collar_plane_deriv
  refine ⟨min e₁ e₂, min (min R₁ R₂) (1 / 4), lt_min h1 h3, lt_min (lt_min h2 h4) (by norm_num), ?_⟩
  intro T N X Z j θ L a S s R h M ext charts φ hφ ⟨rN, rN0, chN⟩ sheet
  have hp := Real.pi_pos
  obtain ⟨-, cl⟩ := H T N X Z j θ L a S s R (h.mono (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨-, c2, c3, ⟨O, Zs, hZs, hX⟩, ⟨ε, f, Ψ, e0, e1, gr⟩, hL, ha, hS, hs, hR, hcut, hR0, ⟨ε', e0', e1', hZ⟩, -, apart, -⟩ := h
  have r2 : R ≤ R₂ := hR0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : R ≤ 1 / 4 := hR0.trans (min_le_right _ _)
  have hc : 0 < filledDoublingC T.d := by linarith
  have scale : filledDoublingScale T.d (filledDoublingA T.d) = filledDoublingC T.d := filledDoublingScale_side T.pole.le T.le_half
  have hRc : 37 / 20 * R ≤ filledDoublingC T.d * Real.pi := by nlinarith [Real.pi_gt_three]
  set g := cutChange L a s R Z with hg
  set m := cutPoint (filledDoublingC T.d) (T.θH j) R with hm
  have cm : Continuous m := (cutPoint_contDiff (n := 0) _ _ _).continuous
  obtain ⟨g0, sg, -, ev⟩ := cl φ hφ
  have ex : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Real.exp x.1 < 37 / 20 := (by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (by simp; norm_num))
  -- the sheet at the cut
  have glue {x : Pl} (hx : Real.exp x.1 < 37 / 20) : X (m x) = cutChart R Z x := by
    rw [hX, ← hZs]
    exact gluedChart_cutPoint apart hc hR hRc (j := Sum.inr j) rfl scale hx
  have cen {x : Pl} (hx : Real.exp x.1 < 37 / 20) : holeDist (sheetTau T.tF (.inr j)) (mixAngle T.θF T.θH (.inr j)) (m x) = R / filledDoublingC T.d * Real.exp x.1 := by
    have k := norm_centreCoord hc (Real.artanh (filledDoublingC T.d)) (T.θH j) (m x)
    rw [centreCoord_cutPoint hc hR (T.θH j) (by nlinarith), norm_polarPoint hR] at k
    change holeDist (Real.artanh (filledDoublingC T.d)) (T.θH j) (m x) = _
    rw [div_mul_eq_mul_div, eq_div_iff hc.ne', mul_comm, ← k]
  have right : ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), m x ∈ closedOutside T R ↔ 0 ≤ x.1 := by
    filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.mpr ex), self_mem_nhdsWithin] with x hx (xD : |x.2| ≤ Real.pi / 2)
    constructor
    · intro k
      have k2 := k.2 (.inr j)
      rw [cen hx.self_of_nhds] at k2
      change R / filledDoublingScale T.d (filledDoublingA T.d) ≤ _ at k2
      rw [scale] at k2
      have q0 : 0 < R / filledDoublingC T.d := div_pos hR hc
      exact Real.one_le_exp_iff.mp (by by_contra q; push Not at q; nlinarith)
    · intro x0
      have t : Tendsto (fun t : ℝ => ((x.1 + t, (1 - t) * x.2) : Pl)) (𝓝[>] 0) (𝓝 x) := by
        have : Continuous fun t : ℝ => ((x.1 + t, (1 - t) * x.2) : Pl) := by fun_prop
        exact (this.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
      refine (closedOutside_closed T R).mem_of_tendsto ((cm.tendsto x).comp t) ?_
      filter_upwards [t.eventually hx, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with t a1 (a2 : 0 < t) a3
      have k := cutPoint_outside hR hRc apart j (x := (x.1 + t, (1 - t) * x.2)) (by change 0 < x.1 + t; linarith) a1 (by
        change |(1 - t) * x.2| < _
        rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith [abs_nonneg x.2])
      exact ⟨k.1.le, fun i => (k.2.2 i).le⟩
  have m0 : m (0, φ) ∈ closedOutside T R := (right.self_of_nhdsWithin (show |φ| ≤ _ from hφ)).mpr le_rfl
  obtain ⟨rX, rX0, chX⟩ := sheet _ m0
  have xM : X (m (0, φ)) ∈ M := chX.into.self_of_nhdsWithin chX.mem
  -- the covering by the sheet chart
  have covX : 𝓝[M] (X (m (0, φ))) ≤ map X (𝓝[{q | filledDoublingA T.d ≤ q.1}] (m (0, φ))) := by
    obtain ⟨Φ, D', y, hΦ, e⟩ := charts _ xM
    rcases (show filledDoublingA T.d ≤ (m (0, φ)).1 from m0.1).lt_or_eq with lt | side
    · exact covers_interior hΦ rX0 chX e (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds lt) fun q hq => le_of_lt (show filledDoublingA T.d < q.1 from hq))
    · have cc : ContinuousAt (fun q : Pl => filledDoublingC T.d * holeDist (Real.artanh (filledDoublingC T.d)) (T.θH j) q) (m (0, φ)) := (continuous_const.mul (continuous_holeDist _ _)).continuousAt
      have v0 : (fun q : Pl => filledDoublingC T.d * holeDist (Real.artanh (filledDoublingC T.d)) (T.θH j) q) (m (0, φ)) = R := by
        beta_reduce
        have := cen (x := (0, φ)) (by simp; norm_num)
        change holeDist (Real.artanh (filledDoublingC T.d)) (T.θH j) (m (0, φ)) = _ at this
        rw [this]; simp; field_simp
      refine covers_edge ext hΦ rX0 chX e ((uniqueDiffOn_convex (convex_halfSpace_ge (LinearMap.isLinear (LinearMap.fst ℝ ℝ ℝ)) _) ⟨(filledDoublingA T.d + 1, 0), mem_interior.mpr ⟨{q | filledDoublingA T.d < q.1}, fun q hq => le_of_lt (show filledDoublingA T.d < q.1 from hq), isOpen_lt continuous_const continuous_fst, by simp⟩⟩) _ chX.mem)
        (l := ContinuousLinearMap.fst ℝ ℝ ℝ) (by simp) (Eventually.of_forall fun q => ?_) ?_
      · change filledDoublingA T.d ≤ q.1 ↔ 0 ≤ q.1 - (m (0, φ)).1
        rw [← side, sub_nonneg]
      · filter_upwards [cc.eventually (lt_mem_nhds (show 3 / 4 * R < _ by rw [v0]; linarith)), cc.eventually (gt_mem_nhds (show _ < 7 / 4 * R by rw [v0]; linarith))] with q q1 q2 q0
        have q0' : q.1 = Real.artanh (filledDoublingC T.d) := by
          have : q.1 - (m (0, φ)).1 = 0 := q0
          rw [← side] at this
          exact sub_eq_zero.mp this
        have n := norm_centreCoord hc (Real.artanh (filledDoublingC T.d)) (T.θH j) q
        have near := gluedChart_near (O := O) (Z := Zs) apart (q := q) (j := Sum.inr j) (by
          change ‖centreCoord (Real.artanh (filledDoublingC T.d)) (T.θH j) (filledDoublingScale T.d (filledDoublingA T.d)) q‖ < _
          rw [scale, n]; linarith)
        rw [hX, near, hZs]
        change ‖Z (centreCoord (Real.artanh (filledDoublingC T.d)) (T.θH j) (filledDoublingScale T.d (filledDoublingA T.d)) q)‖ = 1
        rw [scale]
        exact (hZ.1 _ (by simp [centreCoord, q0']) (by rw [n]; exact q1) (by rw [n]; exact q2)).1
  -- the side of the neck
  have clW := fun (y : ℂ) y0 y1 y2 => K ε' _ _ R θ L _ c2 c3 hR r2 e0' (e1'.trans (min_le_right _ _)) (min_le_right _ _) hL hZ y y0 y1 y2
  have fix : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → planeProj (L.symm (Z (polarPoint R (0, ψ)))) = polarPoint R (0, ψ) := fun ψ hψ => by
    have eR : R = 5 / 2 * (2 / 5 * R) := by ring
    have k := (gr.change _ ha hS hs (by positivity) (hcut.trans eR) (by rw [← eR]; linarith) e0 (n := 2) hψ.le (by rw [← eR]; exact (cl ψ hψ.le).2.2.1)).1
    rw [← eR] at k
    exact k
  have out := cutChange_outer ha hS.le hs hR hcut clW fix hφ sg
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have cg : ContinuousWithinAt g {x | |x.2| ≤ Real.pi / 2} (0, φ) := sg.continuousWithinAt
  have left : ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), g x ∈ halfBox S ↔ x.1 ≤ 0 := by
    have pos : ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), 0 < s * (g x).1 := by
      have c : ContinuousAt (fun w : Pl => s * w.1) (g (0, φ)) := by fun_prop
      refine (c.tendsto.comp cg).eventually (lt_mem_nhds ?_)
      rw [g0]; change 0 < s * (s * S); rw [← mul_assoc, ss, one_mul]; exact hS
    filter_upwards [pos, ev, out] with x a1 a2 a3
    have e : |(g x).1| = s * (g x).1 := by rw [← abs_of_pos a1, abs_mul, hs, one_mul]
    refine ⟨fun k => by by_contra q; exact absurd (a3 (not_le.mp q)) (not_lt.mpr (e ▸ k.1)), fun k => ⟨by rw [e]; exact a2.1 k, a2.2.1⟩⟩
  obtain ⟨B, hB, injB⟩ := chX.injOn_near rX0
  have sub : closedOutside T R ⊆ {q | filledDoublingA T.d ≤ q.1} := fun q hq => hq.1
  have cont {D : Set Pl} {Y : Pl → ExteriorAmbient} {r : ℝ} {ξ z : Pl} (ch : EdgeChart M D ξ r Y z) : ContinuousWithinAt Y D z := by
    obtain ⟨E, sE, eq, -, -⟩ := ch.extends_
    exact sE.continuousAt.continuousWithinAt.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin ch.mem)
  have nl := neck_left_inverse ha hS hs hR (by linarith) hcut gr φ
  exact { mem := hφ, zero := rfl, covers := cutPoint_covers hc hR hφ (ex.mono fun x hx => glue hx) covX, contG := cg, contM := cm.continuousAt.continuousWithinAt, neck := ev.mono fun x hx => hx.2.2
          sheet := nhdsWithin_le_nhds (ex.mono fun x hx => glue hx), left := left, right := right, contN := by rw [g0]; exact cont chN, contX := (cont chX).mono sub, intoN := by rw [g0]; exact chN.into
          intoX := chX.into.filter_mono (nhdsWithin_mono _ sub)
          injN := ⟨{v | |v.2| ≤ Real.pi / 2 → ringInverse a s (planeProj (L.symm (N v))) = v}, by rw [g0]; exact nl, {q | |q.2| ≤ Real.pi / 2}, fun q hq => hq.2, ev.mono fun x hx => hx.2.1, fun p hp q hq e => (hp.1 hp.2).symm.trans ((congrArg (fun P => ringInverse a s (planeProj (L.symm P))) e).trans (hq.1 hq.2))⟩
          injX := ⟨B, hB, _, sub, (eventually_nhdsWithin_iff.mpr (((by fun_prop : ContinuousAt (fun x : Pl => |x.2|) (0, φ)).eventually (gt_mem_nhds (show |((0, φ) : Pl).2| < Real.pi by change |φ| < _; linarith))).mono fun x a1 a2 => (cutPoint_side hc hR a1).mpr a2)), injB⟩ }


end Steklov.Realization.Nonlinear
