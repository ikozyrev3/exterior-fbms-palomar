module

public import SteklovLean.Realization.Analytic.FullCollarMirror
public import SteklovLean.Realization.Analytic.HalfBridgeSymmetry
public import SteklovLean.Realization.Analytic.HalfCollarUnique
public import SteklovLean.Realization.Finite.DoublingFreeBoundaryFamilies

@[expose] public section

/-! **The collar charts at the half centres `j` and `-j` are mirror images** (`doubling_half_collars_mirror`), also when there are full centres. As at the full centres: the mirror image of a chart of the
explicit form at `j` has this form at `-j` (`half_collar_graph_mirror`), and the chart is unique by `half_collar_graph_unique`. -/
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

theorem markPoint_angle (c : ℝ) (φ : Real.Angle) (y : ℂ) : (((markPoint c (Real.Angle.toReal (-φ)) (cj y)).2 : ℝ) : Real.Angle) = -(((markPoint c (Real.Angle.toReal φ) y).2 : ℝ) : Real.Angle) := by
  change ((Real.Angle.toReal (-φ) + -y.im / c : ℝ) : Real.Angle) = -((Real.Angle.toReal φ + y.im / c : ℝ) : Real.Angle)
  rw [Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal, neg_div, Real.Angle.coe_neg, neg_add]

/-- **The normal charts at the boundary marks `φ` and `-φ`.** -/
theorem half_normal_chart_mirror : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ} (_ : 0 < c) (_ : c < 1) (φ : Real.Angle), ∀ y ∈ side true, ∀ s : ℝ, |s| ≤ ε →
    endpoint (halfPhase c (Real.Angle.toReal (-φ)) (cj y), s) = Mir (endpoint (halfPhase c (Real.Angle.toReal φ) y, s)) := by
  obtain ⟨ε, hε, H⟩ := endpoint_relative
  refine ⟨ε, hε, fun {c} hc hc1 φ y hy s hs => ?_⟩
  let x := markPoint c (Real.Angle.toReal φ) y
  let l := Collar.halfLength c (Real.Angle.toReal φ) y
  have m : normalPhase c (markPoint c (Real.Angle.toReal (-φ)) (cj y)) = (Mir (normalPhase c x).1, Mir (normalPhase c x).2) := normalPhase_mirror c x.1 (markPoint_angle c φ y)
  have n1 : 1 ≤ ‖(normalPhase c x).1‖ := halfLength_one hc hc1 (Real.Angle.toReal φ) hy
  have n2 : ‖(normalPhase c x).2‖ = 1 := annulusNormal_norm_one x.1 x.2
  have l0 : 0 < l := zero_lt_one.trans_le n1
  have el : Collar.halfLength c (Real.Angle.toReal (-φ)) (cj y) = l := by
    unfold Collar.halfLength
    rw [m]
    exact SteklovLean.Realization.Flux.mirror_norm _
  have b : |s * l| ≤ ε * ‖(normalPhase c x).1‖ := by
    rw [abs_mul, abs_of_pos l0]
    exact mul_le_mul_of_nonneg_right hs l0.le
  have E := (H _ _ (s * l) n1 n2 b).2.1
  have E' := (H (Mir (normalPhase c x).1) (Mir (normalPhase c x).2) (s * l) (by rwa [SteklovLean.Realization.Flux.mirror_norm]) (by rwa [SteklovLean.Realization.Flux.mirror_norm]) (by rwa [SteklovLean.Realization.Flux.mirror_norm])).2.1
  have e1 := halfPhase_sheet hc hc1 (Real.Angle.toReal φ) hy (s * l)
  have e2 := halfPhase_sheet hc hc1 (Real.Angle.toReal (-φ)) (y := cj y) hy (s * l)
  rw [el, mul_div_cancel_right₀ _ l0.ne', m] at e2
  rw [show Collar.halfLength c (Real.Angle.toReal φ) y = l from rfl, mul_div_cancel_right₀ _ l0.ne'] at e1
  rw [e1, e2]
  exact (E' _).mp (expEndpoint_reflected ((E _).mpr rfl))

/-- Outside the inner blend the interpolation at a half centre does not see the forced tail. -/
theorem halfInterpolant_flp {ρ : ℝ} (hρ : 0 < ρ) {B B' : ℝ → ℝ → ℝ} {gap gap' : Pl → ℝ} {outer outer' : ℝ → Pl → ℝ} (sign : ℝ) {x : Pl} (h2 : (2 * ρ) ^ 2 ≤ articlePregluingRadiusSq x)
    (hB : uncurry B' (flp x) = uncurry B x) (hg : gap' (flp x) = gap x) (ho : (3 * ρ) ^ 2 ≤ articlePregluingRadiusSq x → outer' sign (flp x) = outer sign x) (χ : ℝ → ℝ) (a k c : ℝ) :
    interpolant χ a k c ρ B' gap' outer' sign (flp x) = interpolant χ a k c ρ B gap outer sign x := by
  unfold interpolant articlePregluingThreeStageInterpolation
  rw [articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ (by rw [radiusSq_flp]; exact h2), articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ h2]
  unfold articlePregluingOuterInterpolation
  refine graphBlend_flp (by positivity) (by linarith) (fun _ => ?_) ho
  unfold articlePregluingPlateauGraph
  rw [hB, hg]

/-- **The mirror image of a collar chart at `j` has the explicit form at `-j`.** -/
theorem half_collar_graph_mirror (γ b : ℕ) [NeZero γ] [NeZero b] {α₀ K₀ r₃ C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
    let A := referenceData γ b d z
    let τ := referenceWaist γ b d
    let R := 5 / 2 * Real.sqrt τ
    ∀ (h : collarAtlas A τ d r₃) (B : ZMod b → ℝ → ℝ → ℝ) (gap : ZMod b → ℂ → ℝ), (∀ j, forcedHalfData A τ d α₀ K₀ j (B j) (gap j)) → ∀ (j : ZMod b) (sign : ℝ) (Z : ℂ → ExteriorAmbient),
      IsHalfCollarGraph h j (B j) (gap j) sign C Z → ∃ Z' : ℂ → ExteriorAmbient, IsHalfCollarGraph h (-j) (B (-j)) (gap (-j)) sign C Z' ∧
        ∀ y ∈ side true, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → Z' (cj y) = Mir (Z y) := by
  obtain ⟨ε, hε, chart⟩ := half_normal_chart_mirror
  obtain ⟨ε₁, h₁, refl⟩ := half_bridges_reflected
  obtain ⟨ε₂, h₂, sheet⟩ := outerSheet_reflected
  obtain ⟨C₂, hC₂, ring⟩ := half_height_ring γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (show 0 < min (ε₁ / 5) ε₂ by positivity) one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  let C₀ := C + C₂
  filter_upwards [ring, win, StackOuter.window_collar_height (U := ZMod γ) (V := ZMod b) gp, waist_eventually gp (root_log_small (show 0 < min (min ε (1 / 20)) (1 / (10 * C₀)) by positivity)), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d ring win size small hd hd1 F hF z hz A τ R h B gap hdata j sign Z hZ
  change 0 < d at hd
  let c := realizationCriticalParameter d
  obtain ⟨hc, hc1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have hA : FiniteDoublingDataReflected A := referenceData_reflected z
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have eR : R = 5 / 2 * ρ := rfl
  have R0 : 0 < R := by positivity
  obtain ⟨hv, -, -, -, -, high, smw, -, sw, -⟩ := win F hF z hz
  change ρ ≤ _ at smw
  have w1 := smw.trans (min_le_left _ _)
  have w2 := smw.trans (min_le_right _ _)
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
  let φ : Real.Angle := A.boundaryAngle j
  have ang : A.boundaryAngle (-j) = -φ := hA.2.2.2.1 j
  let N := fun (φ : Real.Angle) (y : ℂ) (s : ℝ) => endpoint (halfPhase c (Real.Angle.toReal φ) y, s)
  let X := fun (φ : Real.Angle) (f : ℝ × ℝ → ℝ) (x : ℂ) => halfFrame c φ (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))
  let u := fun (φ : Real.Angle) (y : ℂ) => doublingSheets τ d A (sideSheet sign) (cylinderPoint (Real.artanh c) (markPoint c (Real.Angle.toReal φ) y))
  let P := fun (φ : Real.Angle) (y : ℂ) => endpoint (normalPhase c (markPoint c (Real.Angle.toReal φ) y), u φ y)
  have mN {y : ℂ} {s : ℝ} (hy : y ∈ side true) (hs : |s| ≤ ε) : N (A.boundaryAngle (-j)) (cj y) s = Mir (N φ y s) := by
    rw [ang]
    exact chart hc hc1 φ y hy s hs
  have mX (f : ℝ × ℝ → ℝ) (x : ℂ) : X (A.boundaryAngle (-j)) (fun w => f (flp w)) (cj x) = Mir (X φ f x) := by
    rw [ang]
    refine Eq.trans ?_ (halfFrame_reflected c φ _)
    refine congrArg (halfFrame c (-φ)) ?_
    rw [← SteklovLean.Realization.Flux.mirror_chart]
    refine congrArg sphereChart ?_
    ext k
    fin_cases k <;> simp [articlePregluingVerticalGraphPoint, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, SteklovLean.Realization.Flux.flip]
  have mu (y : ℂ) : u (A.boundaryAngle (-j)) (cj y) = u φ y := by
    rw [ang]
    have e : cylinderPoint (Real.artanh c) (markPoint c (Real.Angle.toReal (-φ)) (cj y)) = cylinderAngularReflection (cylinderPoint (Real.artanh c) (markPoint c (Real.Angle.toReal φ) y)) :=
      Prod.ext rfl (markPoint_angle c φ y)
    change doublingSheets τ d A _ (cylinderPoint _ (markPoint c (Real.Angle.toReal (-φ)) (cj y))) = doublingSheets τ d A _ _
    rw [e]
    simp only [doublingSheets, finiteDoublingField_reflection _ d _ hA]
  have mP {x y : ℂ} (sy : y ∈ side true) (x1 : 4 * ρ ≤ ‖x‖) (x2 : ‖x‖ < 5 * ρ) (hy : ‖y - x‖ ≤ R / 10) : P (A.boundaryAngle (-j)) (cj y) = Mir (P φ y) := by
    have r1 := ring F hF z hz (sideSheet sign) j (4 * ρ) (by change ρ ≤ _; linarith) le_rfl
    have b := (ring_lipschitz_side (f := fun w => u φ w / Collar.halfLength c (Real.Angle.toReal φ) w) (by positivity) r1 (x := x) (r := R / 10) (by linarith) (by linarith) sy sy hy hy).2
    have e1 : P φ y = N φ y (u φ y / Collar.halfLength c (Real.Angle.toReal φ) y) := (halfPhase_sheet hc hc1 _ sy _).symm
    have el : Collar.halfLength c (Real.Angle.toReal (A.boundaryAngle (-j))) (cj y) = Collar.halfLength c (Real.Angle.toReal φ) y := by
      rw [ang]
      unfold Collar.halfLength
      rw [show normalPhase c (markPoint c (Real.Angle.toReal (-φ)) (cj y)) = _ from normalPhase_mirror c _ (markPoint_angle c φ y)]
      exact SteklovLean.Realization.Flux.mirror_norm _
    have e2 : P (A.boundaryAngle (-j)) (cj y) = N (A.boundaryAngle (-j)) (cj y) (u φ y / Collar.halfLength c (Real.Angle.toReal φ) y) := by
      have := halfPhase_sheet hc hc1 (Real.Angle.toReal (A.boundaryAngle (-j))) (y := cj y) sy (u (A.boundaryAngle (-j)) (cj y))
      rw [el, mu] at this
      change endpoint (_, u (A.boundaryAngle (-j)) (cj y)) = _
      rw [mu]
      exact this.symm
    rw [e1, e2]
    exact mN sy (b.trans (by linarith))
  have nc (w : ℂ) : ‖cj w‖ = ‖w‖ := Complex.norm_conj w
  have onto (x : ℂ) : ∃ w, cj w = x := ⟨cj x, Complex.conj_conj x⟩
  obtain ⟨rB, rg⟩ := refl hd hd1.le ht (show 4 * ρ < ε₁ by linarith) hA j (hdata j) (hdata (-j))
  have dB {w : ℂ} (hw : ‖w‖ ≤ 4 * ρ) : uncurry (B (-j)) (flp (w.re, w.im)) = uncurry (B j) (w.re, w.im) :=
    rB _ ((max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w) : ‖(w.re, w.im)‖ ≤ ‖w‖).trans hw)
  have dg {w : ℂ} (sw : w ∈ side true) (h1 : ρ ≤ ‖w‖) (hw : ‖w‖ ≤ 4 * ρ) : gapPlane (gap (-j)) (flp (w.re, w.im)) = gapPlane (gap j) (w.re, w.im) := by
    refine rg _ ⟨sw, ?_⟩
    rw [radiusSq_complex]
    exact ⟨pow_le_pow_left₀ hρ.le h1 2, pow_le_pow_left₀ (norm_nonneg _) hw 2⟩
  have dO {w : ℂ} (sw' : w ∈ side true) (h1 : 3 * ρ ≤ ‖w‖) (hw : ‖w‖ ≤ 4 * ρ) : h.outerData (-j) sign (flp (w.re, w.im)) = h.outerData j sign (w.re, w.im) := by
    refine collar_outerData_mirror hA h (fun i k y hy => ?_) j sign ?_
    · obtain ⟨p1, -, -⟩ := h.source_spec i k hy
      have h1 := size _ hv A high sw i _ p1.1
      refine sheet ?_ (annulusCylinderPosition_exterior hc hc1 _) (h1.trans w2)
      simp only [doublingSheets, finiteDoublingField_reflection _ d _ hA]
    · have e : physicalRadiusFlatDisplacement (w.re, w.im) = ‖w‖ := by
        change Real.sqrt (articlePregluingRadiusSq (w.re, w.im)) = _
        rw [radiusSq_complex, Real.sqrt_sq (norm_nonneg _)]
      exact ⟨sw', by rw [e]; exact h1, by rw [e]; exact hw⟩
  obtain ⟨f, Φ, ξ, H, ⟨f1, f2, f3⟩, z1, z2, z3, z4, z5, z6⟩ := hZ
  have near {y : ℂ} (sy : y ∈ side true) (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : 13 / 20 * R < ‖Φ y‖ ∧ ‖Φ y‖ < 37 / 20 * R := by
    have a := norm_sub_norm_le y (Φ y)
    have a' := norm_sub_norm_le (Φ y) y
    rw [norm_sub_rev] at a
    have := (z3 y sy).2
    constructor <;> linarith
  have mNH {y : ℂ} (sy : y ∈ side true) (y1 : 13 / 20 * R < ‖y‖) (y2 : ‖y‖ < 37 / 20 * R) : N (A.boundaryAngle (-j)) (cj y) (H y) = Mir (N φ y (H y)) := mN sy ((z5 y sy y1 y2).2.2.1.trans (by linarith))
  let Z' : ℂ → ExteriorAmbient := fun y => N (A.boundaryAngle (-j)) (cj (Φ (cj y))) (H (cj (cj (Φ (cj y)))))
  have eZ (y : ℂ) : Z' (cj y) = N (A.boundaryAngle (-j)) (cj (Φ y)) (H (Φ y)) := by
    simp only [Z', Complex.conj_conj]
  refine ⟨Z', ⟨fun w => f (flp w), fun y => cj (Φ (cj y)), fun y => cj (ξ (cj y)), fun y => H (cj y), ⟨fun x x0 x1 x2 => ?_, fun x x0 x1 x2 χ a k c' => ?_, fun x x0 x1 x2 => ?_⟩, fun y _ => rfl, fun y y0 => ?_, fun y sy => ?_, fun x sx hx => ?_, fun y sy y1 y2 => ?_, fun y sy y1 y2 => ?_⟩, fun y sy y1 y2 => ?_⟩
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at x1 x2
    change w ∈ side true at x0
    change _ * ρ < _ at x1
    change _ ≤ 3 * ρ at x2
    change articlePregluingPlateauGraph sign (uncurry (B (-j))) (gapPlane (gap (-j))) (flp (w.re, w.im)) = f (flp (flp (w.re, w.im)))
    rw [flp_flp, ← f1 w x0 x1 x2]
    unfold articlePregluingPlateauGraph
    rw [dB (by linarith), dg x0 (by linarith) (by linarith)]
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at x1 x2
    change w ∈ side true at x0
    change 2 * ρ ≤ _ at x1
    change _ < 4 * ρ at x2
    change interpolant χ a k c' ρ (B (-j)) (gapPlane (gap (-j))) (h.outerData (-j)) sign (flp (w.re, w.im)) = f (flp (flp (w.re, w.im)))
    rw [flp_flp, ← f2 w x0 x1 x2 χ a k c']
    exact halfInterpolant_flp (x := (w.re, w.im)) hρ sign (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) x1 2) (dB x2.le) (dg x0 (by linarith) x2.le)
      (fun h3 => dO x0 (by rw [radiusSq_complex] at h3; exact le_of_sq_le_sq h3 (norm_nonneg _)) x2.le) χ a k c'
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at x1 x2
    change w ∈ side true at x0
    change 4 * ρ ≤ _ at x1
    change _ < 5 * ρ at x2
    obtain ⟨y, sy, y1, y2⟩ := f3 w x0 x1 x2
    refine ⟨cj y, sy, by rw [← map_sub, nc]; exact y1, ?_⟩
    change X (A.boundaryAngle (-j)) (fun w => f (flp w)) (cj w) = P (A.boundaryAngle (-j)) (cj y)
    rw [mX, mP sy x1 x2 y1]
    exact congrArg _ y2
  · obtain ⟨w, rfl⟩ := onto y
    have w0 : w ≠ 0 := fun e => y0 (by rw [e, map_zero])
    have ed : cj (R • dir (cj w)) = R • dir w := by simp only [dir, cj_smul, nc, Complex.conj_conj]
    have ed' : R • dir (cj w) = cj (R • dir w) := by simp only [dir, cj_smul, nc]
    change cj (Φ (cj (cj w))) = cj w + cutBump (‖cj w‖ / R) • (cj (Φ (cj (R • dir (cj w)))) - R • dir (cj w))
    rw [ed, Complex.conj_conj, nc, ed', ← map_sub, ← cj_smul, ← map_add, ← z2 w w0]
  · obtain ⟨w, rfl⟩ := onto y
    change w ∈ side true at sy
    change cj (Φ (cj (cj w))) ∈ side true ∧ ‖cj (Φ (cj (cj w))) - cj w‖ ≤ _
    rw [Complex.conj_conj, ← map_sub, nc]
    exact z3 w sy
  · obtain ⟨w, rfl⟩ := onto x
    rw [nc] at hx
    change w ∈ side true at sx
    change ‖w‖ = R at hx
    obtain ⟨a1, a2⟩ := near sx (by rw [hx]; linarith) (by rw [hx]; linarith)
    change X (A.boundaryAngle (-j)) (fun w => f (flp w)) (cj w) = Z' (cj w)
    rw [eZ, mNH (z3 w sx).1 a1 a2, mX]
    exact congrArg _ (z4 w sx hx)
  · obtain ⟨w, rfl⟩ := onto y
    rw [nc] at y1 y2
    change w ∈ side true at sy
    obtain ⟨a0, a1, a2, a3⟩ := z5 w sy y1 y2
    change cj w + cj (ξ (cj (cj w))) ∈ side true ∧ ‖cj (ξ (cj (cj w)))‖ ≤ _ ∧ |H (cj (cj w))| ≤ _ ∧ X (A.boundaryAngle (-j)) (fun w => f (flp w)) (cj w + cj (ξ (cj (cj w)))) = N (A.boundaryAngle (-j)) (cj w) (H (cj (cj w)))
    rw [Complex.conj_conj, nc, ← map_add, mX, mNH sy y1 y2]
    exact ⟨a0, a1, a2, congrArg _ a3⟩
  · obtain ⟨w, rfl⟩ := onto y
    rw [nc] at y1 y2
    change w ∈ side true at sy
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
    have a := z6 w sy y1 y2
    rw [z1 w sy, e] at a
    change Z' (cj w) = P (A.boundaryAngle (-j)) (cj w)
    rw [eZ, e, mNH sy (by linarith) y2, mP (x := w) sy (by linarith) (by linarith) (by rw [sub_self, norm_zero]; positivity)]
    exact congrArg _ a
  · obtain ⟨a1, a2⟩ := near sy y1 y2
    rw [eZ, mNH (z3 y sy).1 a1 a2, z1 y sy]

/-- The collar charts at the half centres `j` and `-j` are mirror images, for all matched data and all charts of the explicit form. -/
def HalfCollarsMirror (C : ℝ) {γ b : ℕ} [NeZero γ] [NeZero b] (d τ α K r : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)) : Prop :=
  ∀ (h : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (gap : ZMod b → ℂ → ℝ), (∀ j, forcedHalfData A τ d α K j (B j) (gap j)) →
    ∀ (j : ZMod b) (sign : ℝ), |sign| = 1 → ∀ Z Z' : ℂ → ExteriorAmbient, IsHalfCollarGraph h j (B j) (gap j) sign C Z → IsHalfCollarGraph h (-j) (B (-j)) (gap (-j)) sign C Z' →
      ∀ y ∈ side true, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → Z' (cj y) = Mir (Z y)

/-- **The collar charts at the half centres of the doublings are mirror images in space.** -/
theorem doubling_half_collars_mirror (γ b : ℕ) [NeZero γ] [NeZero b] {α K r C : ℝ} (ha : 0 < α) (ha1 : α < 1) (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → HalfCollarsMirror C d (referenceWaist γ b d) α K r (referenceData γ b d z) := by
  filter_upwards [half_collar_graph_mirror γ b (α₀ := α) (K₀ := K) (r₃ := r) hC, half_collar_graph_unique γ b (K₀ := K) (r₃ := r) ha ha1 hC] with d mir uniq F hF z hz h B gap hdata j sign hs Z Z' hZ hZ' y sy y1 y2
  obtain ⟨Z₁, g1, g2⟩ := mir F hF z hz h B gap hdata j sign Z hZ
  rw [← g2 y sy y1 y2]
  exact uniq F hF z hz h (-j) _ _ (hdata (-j)) sign hs Z' Z₁ hZ' g1 (cj y) sy (by rw [Complex.norm_conj]; exact y1) (by rw [Complex.norm_conj]; exact y2)


end Steklov.Realization.Analytic
