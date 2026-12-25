module

public import SteklovLean.Realization.Analytic.ForceFactors
public import SteklovLean.Realization.Analytic.FullBridgeSymmetry
public import SteklovLean.Realization.Analytic.FullCollarUnique
public import SteklovLean.Realization.Analytic.HalfOuterMirror

@[expose] public section

/-! **The collar charts at the full centres `i` and `-i` are mirror images** (`doubling_full_collars_mirror`). The mirror image of a chart of the explicit form `IsFullCollarGraph` at `i` has this form at
`-i` (`full_collar_graph_mirror`), and the chart is unique by `full_collar_graph_unique`. -/
noncomputable section
open Filter Set Metric Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Interface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror
local notation "cj" => starRingEnd ℂ

theorem cj_smul (r : ℝ) (z : ℂ) : cj (r • z) = r • cj z := by
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem flp_flp (x : Pl) : flp (flp x) = x := Prod.ext rfl (neg_neg _)

/-- The position and the normal at opposite angles. -/
theorem normalPhase_mirror (c t : ℝ) {θ θ' : ℝ} (h : (θ' : Real.Angle) = -(θ : Real.Angle)) : normalPhase c (t, θ') = (Mir (normalPhase c (t, θ)).1, Mir (normalPhase c (t, θ)).2) := by
  have hc : Real.cos θ' = Real.cos θ := by rw [← Real.Angle.cos_coe, h, Real.Angle.cos_neg, Real.Angle.cos_coe]
  have hs : Real.sin θ' = -Real.sin θ := by rw [← Real.Angle.sin_coe, h, Real.Angle.sin_neg, Real.Angle.sin_coe]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [normalPhase, annulusPosition, annulusCoordinates, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, hc, hs]
  · ext i
    fin_cases i <;> simp [normalPhase, annulusNormal, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, hc, hs]

theorem centreMark_angle (φ : Real.Angle) (t l : ℝ) (y : ℂ) : (((centreMark t (Real.Angle.toReal (-φ)) l (cj y)).2 : ℝ) : Real.Angle) = -(((centreMark t (Real.Angle.toReal φ) l y).2 : ℝ) : Real.Angle) := by
  change ((Real.Angle.toReal (-φ) + -y.im / l : ℝ) : Real.Angle) = -((Real.Angle.toReal φ + y.im / l : ℝ) : Real.Angle)
  rw [Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal, neg_div, Real.Angle.coe_neg, neg_add]

/-- **The normal charts at the angles `φ` and `-φ`.** -/
theorem normal_chart_mirror : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ} (_ : 0 < c) (_ : c < 1) (t : ℝ) (φ : Real.Angle) (y : ℂ) (s : ℝ), 12 ≤ annulusRadius c t → ‖y‖ ≤ 1 / 2 → |s| ≤ ε →
    endpoint (normalPhase c (centreMark t (Real.Angle.toReal (-φ)) (annulusRadius c t) (cj y)), s) = Mir (endpoint (normalPhase c (centreMark t (Real.Angle.toReal φ) (annulusRadius c t) y), s)) := by
  obtain ⟨ε, hε, H⟩ := endpoint_relative
  refine ⟨ε, hε, fun {c} hc hc1 t φ y s h12 hy hs => ?_⟩
  let x := centreMark t (Real.Angle.toReal φ) (annulusRadius c t) y
  have m : normalPhase c (centreMark t (Real.Angle.toReal (-φ)) (annulusRadius c t) (cj y)) = (Mir (normalPhase c x).1, Mir (normalPhase c x).2) := normalPhase_mirror c x.1 (centreMark_angle φ t _ y)
  have n1 : 1 ≤ ‖(normalPhase c x).1‖ := by
    have r4 : 4 ≤ annulusRadius c x.1 := Collar.far_radius t h12 ((Complex.abs_re_le_norm y).trans hy)
    have := annulusPosition_norm_sq c hc hc1 x.1 x.2
    change 1 ≤ ‖annulusPosition c x.1 x.2‖
    nlinarith [sq_nonneg (annulusHeight c x.1), norm_nonneg (annulusPosition c x.1 x.2)]
  have n2 : ‖(normalPhase c x).2‖ = 1 := annulusNormal_norm_one x.1 x.2
  have b : |s| ≤ ε * ‖(normalPhase c x).1‖ := hs.trans (le_mul_of_one_le_right hε.le n1)
  have E := (H _ _ s n1 n2 b).2.1
  have E' := (H (Mir (normalPhase c x).1) (Mir (normalPhase c x).2) s (by rwa [SteklovLean.Realization.Flux.mirror_norm]) (by rwa [SteklovLean.Realization.Flux.mirror_norm]) (by rwa [SteklovLean.Realization.Flux.mirror_norm])).2.1
  rw [m]
  exact (E' _).mp (expEndpoint_reflected ((E _).mpr rfl))

/-- Outside the inner blend the interpolation does not see the forced tail. -/
theorem fullInterpolant_flp {ρ : ℝ} (hρ : 0 < ρ) {B B' : ℝ → ℝ → ℝ} {gap gap' : Pl → ℝ} {outer outer' : ℝ → Pl → ℝ} (sign : ℝ) {x : Pl} (h2 : (2 * ρ) ^ 2 ≤ articlePregluingRadiusSq x)
    (hB : uncurry B' (flp x) = uncurry B x) (hg : gap' (flp x) = gap x) (ho : outer' sign (flp x) = outer sign x) (χ : ℝ → ℝ) (a k b c : ℝ) :
    fullInterpolant χ a k b c ρ B' gap' outer' sign (flp x) = fullInterpolant χ a k b c ρ B gap outer sign x := by
  unfold fullInterpolant articlePregluingThreeStageInterpolation
  rw [articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ (by rw [radiusSq_flp]; exact h2), articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ h2]
  unfold articlePregluingOuterInterpolation articlePregluingGraphBlend articlePregluingPlateauGraph
  rw [radialWeight_flp, hB, hg, ho]

/-- **The mirror image of a collar chart at `i` has the explicit form at `-i`.** -/
theorem full_collar_graph_mirror (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
    let c := realizationCriticalParameter d
    let A := referenceData γ b d z
    let τ := referenceWaist γ b d
    let R := 5 / 2 * Real.sqrt τ
    ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (B gap : ZMod γ → ℝ × ℝ → ℝ), (∀ i, fullMatchedData A τ d α₀ K₀ i (B i) (gap i)) → ∀ (i : ZMod γ) (sign : ℝ) (Z : ℂ → ExteriorAmbient),
      IsFullCollarGraph hc hc1 h i (B i) (gap i) sign C Z → ∃ Z' : ℂ → ExteriorAmbient, IsFullCollarGraph hc hc1 h (-i) (B (-i)) (gap (-i)) sign C Z' ∧
        ∀ y : ℂ, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → Z' (cj y) = Mir (Z y) := by
  obtain ⟨ε, hε, chart⟩ := normal_chart_mirror
  obtain ⟨δ, hδ, outer⟩ := fullGraphs_mirror
  obtain ⟨C₂, hC₂, ring⟩ := full_height_ring γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b hδ one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let C₀ := C + C₂
  filter_upwards [ring, win, matched_centres γ b, full_centres_far 1, doubling_full_bridges_reflected γ b, waist_eventually gp (root_log_small (show 0 < min (min ε (1 / 20)) (1 / (10 * C₀)) by positivity)), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d ring win cen far refl small hd hd1 F hF z hz c A τ R hc hc1 h B gap hdata i sign Z hZ
  change 0 < d at hd
  have hA : FiniteDoublingDataReflected A := referenceData_reflected z
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have eR : R = 5 / 2 * ρ := rfl
  have R0 : 0 < R := by positivity
  obtain ⟨hv, -, -, -, -, -, smδ, -, -, -, -, -, ctrl, diff⟩ := win F hF z hz
  obtain ⟨sm, sl, -⟩ := small _ hv
  have smε : ρ ≤ ε := sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sm1 : ρ ≤ 1 / 20 := sm.trans ((min_le_left _ _).trans (min_le_right _ _))
  replace sm : ρ ≤ 1 / (10 * C₀) := sm.trans (min_le_right _ _)
  replace sl : ρ * |Real.log τ| ≤ 1 / (10 * C₀) := sl.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at sm sl
  have ρρ : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  have L0 : 0 ≤ τ * |Real.log τ| := by positivity
  have K1 : C * τ ≤ ρ / 10 := by
    have : C * τ ≤ C₀ * τ := mul_le_mul_of_nonneg_right (by simp only [C₀]; linarith) ht.le
    rw [← ρρ] at this ⊢
    nlinarith
  have K0 : C₀ * (τ * |Real.log τ|) ≤ ρ / 10 := by
    calc C₀ * (τ * |Real.log τ|) = ρ * |Real.log τ| * (10 * C₀) * (ρ / 10) := by rw [← ρρ]; ring
      _ ≤ 1 * (ρ / 10) := mul_le_mul_of_nonneg_right sl (by positivity)
      _ = _ := one_mul _
  have K2 : C * (τ * |Real.log τ|) ≤ ρ / 10 := (mul_le_mul_of_nonneg_right (by simp only [C₀]; linarith) L0).trans K0
  have K3 : C₂ * (τ * |Real.log τ|) ≤ ρ / 10 := (mul_le_mul_of_nonneg_right (by simp only [C₀]; linarith) L0).trans K0
  let p := (A.fullPole i).val
  have pole : (A.fullPole (-i)).val = (p.1, -p.2) := hA.2.2.1 i
  have h12 : 12 ≤ annulusRadius c p.1 := far _ (cen F hF z hz i)
  let S := fun (q : HalfCylinder (Real.artanh c)) (y : ℂ) (s : ℝ) => endpoint (normalPhase c (centreMark q.1 (Real.Angle.toReal q.2) (annulusRadius c q.1) y), s)
  let X := fun (q : HalfCylinder (Real.artanh c)) (f : ℝ × ℝ → ℝ) (x : ℂ) => fullPlace hc hc1 q (articlePregluingVerticalGraphPoint f (x.re, x.im))
  let u := fun (q : HalfCylinder (Real.artanh c)) (y : ℂ) => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (centreMark q.1 (Real.Angle.toReal q.2) (annulusRadius c q.1) y))
  have mS (y : ℂ) (s : ℝ) (hy : ‖y‖ ≤ 1 / 2) (hs : |s| ≤ ε) : S (A.fullPole (-i)).val (cj y) s = Mir (S p y s) := by
    rw [pole]
    exact chart hc hc1 p.1 p.2 y s h12 hy hs
  have mX (f : ℝ × ℝ → ℝ) (x : ℂ) : X (A.fullPole (-i)).val (fun w => f (flp w)) (cj x) = Mir (X p f x) := by
    rw [pole]
    refine Eq.trans ?_ (fullPlace_mirror hc hc1 p _)
    refine congrArg (fullPlace hc hc1 (p.1, -p.2)) ?_
    ext k
    fin_cases k <;> simp [articlePregluingVerticalGraphPoint, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, SteklovLean.Realization.Flux.flip]
  have mu (y : ℂ) : u (A.fullPole (-i)).val (cj y) = u p y := by
    rw [pole]
    have e : cylinderPoint (Real.artanh c) (centreMark p.1 (Real.Angle.toReal (-p.2)) (annulusRadius c p.1) (cj y)) = cylinderAngularReflection (cylinderPoint (Real.artanh c) (centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y)) :=
      Prod.ext rfl (centreMark_angle p.2 p.1 _ y)
    change doublingSheets τ d A _ (cylinderPoint _ (centreMark p.1 (Real.Angle.toReal (-p.2)) (annulusRadius c p.1) (cj y))) = doublingSheets τ d A _ _
    rw [e]
    simp only [doublingSheets, finiteDoublingField_reflection _ d _ hA]
  have bu {x y : ℂ} (x1 : 4 * ρ ≤ ‖x‖) (x2 : ‖x‖ < 5 * ρ) (hy : ‖y - x‖ ≤ R / 10) : |u p y| ≤ ε := by
    obtain ⟨r1, r2⟩ := ring F hF z hz (sideSheet sign) i (4 * ρ) (by change ρ ≤ _; linarith) le_rfl
    exact ((ring_lipschitz (f := u p) (by positivity) r1 r2 (x := x) (r := R / 10) (by linarith) (by linarith) hy hy).2).trans (by linarith)
  have nc (w : ℂ) : ‖cj w‖ = ‖w‖ := Complex.norm_conj w
  have onto (x : ℂ) : ∃ w, cj w = x := ⟨cj x, Complex.conj_conj x⟩
  -- the middle graph, the gap and the outer heights
  have dB {w : ℂ} (hw : ‖w‖ ≤ 4 * ρ) : B (-i) (flp (w.re, w.im)) = B i (w.re, w.im) := by
    refine (refl _ hA α₀ K₀ B gap hdata i _).1 ?_
    change ‖(w.re, w.im)‖ ≤ 2 * R
    exact (max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w) : ‖(w.re, w.im)‖ ≤ ‖w‖).trans (by linarith)
  have dg {w : ℂ} (h1 : ρ ≤ ‖w‖) (hw : ‖w‖ ≤ 4 * ρ) : gap (-i) (flp (w.re, w.im)) = gap i (w.re, w.im) := by
    have e : physicalRadiusFlatDisplacement (w.re, w.im) = ‖w‖ := by
      change Real.sqrt (articlePregluingRadiusSq (w.re, w.im)) = _
      rw [radiusSq_complex, Real.sqrt_sq (norm_nonneg _)]
    exact (refl _ hA α₀ K₀ B gap hdata i _).2 (by rw [e]; exact h1) (by rw [e]; exact hw)
  have dO {w : ℂ} (h1 : ρ ≤ ‖w‖) (hw : ‖w‖ ≤ 4 * ρ) : h.outer hc hc1 (-i) sign (flp (w.re, w.im)) = h.outer hc hc1 i sign (w.re, w.im) := by
    refine outer hc hc1 (critical_neck_lower hd hd1) hA ht smδ ctrl diff h i sign _ ?_
    change articlePregluingRadiusSq (w.re, w.im) ∈ Icc (ρ ^ 2) ((4 * ρ) ^ 2)
    rw [radiusSq_complex]
    exact ⟨pow_le_pow_left₀ hρ.le h1 2, pow_le_pow_left₀ (norm_nonneg _) hw 2⟩
  obtain ⟨f, Φ, ξ, H, ⟨f1, f2, f3⟩, z1, z2, z3, z4, z5, z6⟩ := hZ
  have near {y : ℂ} (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : 13 / 20 * R < ‖Φ y‖ ∧ ‖Φ y‖ < 37 / 20 * R := by
    have a := norm_sub_norm_le y (Φ y)
    have a' := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at a
    have := z3 y
    constructor <;> linarith
  have mSH {y : ℂ} (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : S (A.fullPole (-i)).val (cj y) (H y) = Mir (S p y (H y)) := mS y _ (by linarith) ((z5 y y1 y2).2.1.trans (by linarith))
  let Z' : ℂ → ExteriorAmbient := fun y => S (A.fullPole (-i)).val (cj (Φ (cj y))) (H (cj (cj (Φ (cj y)))))
  have eZ (y : ℂ) : Z' (cj y) = S (A.fullPole (-i)).val (cj (Φ y)) (H (Φ y)) := by
    simp only [Z', Complex.conj_conj]
  refine ⟨Z', ⟨fun w => f (flp w), fun y => cj (Φ (cj y)), fun y => cj (ξ (cj y)), fun y => H (cj y), ⟨fun x x1 x2 => ?_, fun x x1 x2 χ a k b' c' => ?_, fun x x1 x2 => ?_⟩, fun y => rfl, fun y y0 => ?_, fun y => ?_, fun x hx => ?_, fun y y1 y2 => ?_, fun y y1 y2 => ?_⟩, fun y y1 y2 => ?_⟩
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at x1 x2
    change _ * ρ < _ at x1
    change _ ≤ 3 * ρ at x2
    change articlePregluingPlateauGraph sign (B (-i)) (gap (-i)) (flp (w.re, w.im)) = f (flp (flp (w.re, w.im)))
    rw [flp_flp, ← f1 w x1 x2]
    unfold articlePregluingPlateauGraph
    rw [dB (by linarith), dg (by linarith) (by linarith)]
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at x1 x2
    change 2 * ρ ≤ _ at x1
    change _ < 4 * ρ at x2
    change fullInterpolant χ a k b' c' ρ (curry (B (-i))) (gap (-i)) (h.outer hc hc1 (-i)) sign (flp (w.re, w.im)) = f (flp (flp (w.re, w.im)))
    rw [flp_flp, ← f2 w x1 x2 χ a k b' c']
    exact fullInterpolant_flp (x := (w.re, w.im)) (B := curry (B i)) (B' := curry (B (-i))) hρ sign (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) x1 2) (dB x2.le) (dg (by linarith) x2.le) (dO (by linarith) x2.le) χ a k b' c'
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at x1 x2
    change 4 * ρ ≤ _ at x1
    change _ < 5 * ρ at x2
    obtain ⟨y, y1, y2⟩ := f3 w x1 x2
    refine ⟨cj y, by rw [← map_sub, nc]; exact y1, ?_⟩
    have ny := norm_sub_norm_le y w
    change X (A.fullPole (-i)).val (fun w => f (flp w)) (cj w) = S (A.fullPole (-i)).val (cj y) (u (A.fullPole (-i)).val (cj y))
    rw [mX, mu, mS y _ (by change ‖y - w‖ ≤ R / 10 at y1; linarith) (bu x1 x2 y1)]
    exact congrArg _ y2
  · obtain ⟨w, rfl⟩ := onto y
    have w0 : w ≠ 0 := fun e => y0 (by rw [e, map_zero])
    have ed : cj (R • dir (cj w)) = R • dir w := by simp only [dir, cj_smul, nc, Complex.conj_conj]
    have ed' : R • dir (cj w) = cj (R • dir w) := by simp only [dir, cj_smul, nc]
    change cj (Φ (cj (cj w))) = cj w + cutBump (‖cj w‖ / R) • (cj (Φ (cj (R • dir (cj w)))) - R • dir (cj w))
    rw [ed, Complex.conj_conj, nc, ed', ← map_sub, ← cj_smul, ← map_add, ← z2 w w0]
  · obtain ⟨w, rfl⟩ := onto y
    change ‖cj (Φ (cj (cj w))) - cj w‖ ≤ _
    rw [Complex.conj_conj, ← map_sub, nc]
    exact z3 w
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at hx
    change ‖w‖ = R at hx
    obtain ⟨a1, a2⟩ := near (y := w) (by rw [hx]; linarith) (by rw [hx]; linarith)
    change X (A.fullPole (-i)).val (fun w => f (flp w)) (cj w) = Z' (cj w)
    rw [eZ, mSH a1 a2, mX]
    exact congrArg _ (z4 w hx)
  · obtain ⟨w, rfl⟩ := onto y
    rw [nc] at y1 y2
    obtain ⟨a1, a2, a3⟩ := z5 w y1 y2
    change ‖cj (ξ (cj (cj w)))‖ ≤ _ ∧ |H (cj (cj w))| ≤ _ ∧ X (A.fullPole (-i)).val (fun w => f (flp w)) (cj w + cj (ξ (cj (cj w)))) = S (A.fullPole (-i)).val (cj w) (H (cj (cj w)))
    rw [Complex.conj_conj, nc, ← map_add, mX, mSH y1 y2]
    exact ⟨a1, a2, congrArg _ a3⟩
  · obtain ⟨w, rfl⟩ := onto y
    rw [nc] at y1 y2
    change 33 / 20 * R ≤ _ at y1
    change _ < 37 / 20 * R at y2
    have w0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at y1
      linarith
    have b0 : cutBump (‖w‖ / R) = 0 := cutBump.zero_of_le_dist (by
      have : 33 / 20 ≤ ‖w‖ / R := (le_div_iff₀ R0).mpr y1
      rw [Real.dist_eq]
      exact (show (1 / 4 : ℝ) ≤ ‖w‖ / R - 1 by linarith).trans (le_abs_self _))
    have e : Φ w = w := by rw [z2 w w0, b0, zero_smul, add_zero]
    have a := z6 w y1 y2
    rw [z1] at a
    change Z' (cj w) = S (A.fullPole (-i)).val (cj w) (u (A.fullPole (-i)).val (cj w))
    rw [eZ, e, mSH (by linarith) y2, mu, mS w _ (by linarith) (bu (x := w) (by linarith) (by linarith) (by rw [sub_self, norm_zero]; positivity))]
    rw [e] at a
    exact congrArg _ a
  · obtain ⟨a1, a2⟩ := near y1 y2
    rw [eZ, mSH a1 a2, z1]

/-- The collar charts at `i` and `-i` are mirror images, for all matched data and all charts of the explicit form. -/
def FullCollarsMirror (C : ℝ) {γ b : ℕ} [NeZero γ] [NeZero b] (d τ α K : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)) : Prop :=
  ∀ (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d) (B gap : ZMod γ → ℝ × ℝ → ℝ), (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
    ∀ (i : ZMod γ) (sign : ℝ), |sign| = 1 → ∀ Z Z' : ℂ → ExteriorAmbient, IsFullCollarGraph hc hc1 h i (B i) (gap i) sign C Z → IsFullCollarGraph hc hc1 h (-i) (B (-i)) (gap (-i)) sign C Z' →
      ∀ y : ℂ, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → Z' (cj y) = Mir (Z y)

/-- **The collar charts at the full centres of the doublings are mirror images in space.** -/
theorem doubling_full_collars_mirror (γ b : ℕ) [NeZero γ] [NeZero b] {α K C : ℝ} (ha : 0 < α) (ha1 : α < 1) (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → FullCollarsMirror C d (referenceWaist γ b d) α K (referenceData γ b d z) := by
  filter_upwards [full_collar_graph_mirror γ b (α₀ := α) (K₀ := K) hC, full_collar_graph_unique γ b (K₀ := K) ha ha1 hC] with d mir uniq F hF z hz hc hc1 h B gap hdata i sign hs Z Z' hZ hZ' y y1 y2
  obtain ⟨Z₁, g1, g2⟩ := mir F hF z hz hc hc1 h B gap hdata i sign Z hZ
  rw [← g2 y y1 y2]
  exact uniq F hF z hz hc hc1 h (-i) _ _ (hdata (-i)) sign hs Z' Z₁ hZ' g1 (cj y) (by rw [Complex.norm_conj]; exact y1) (by rw [Complex.norm_conj]; exact y2)


end Steklov.Realization.Analytic
