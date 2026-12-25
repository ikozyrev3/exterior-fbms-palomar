module

public import SteklovLean.Realization.Flux.HalfBase
public import SteklovLean.Realization.Nonlinear.MirrorFrames

@[expose] public section

/-! **Half bridges with force zero are symmetric.** If the middle graphs, the half gaps and the outer heights of two half bridges are carried to each other by `y ↦ -y` in the regions where they are used, and the forces are zero, then the
half bridges are mirror images: `Y' (σ, -φ) = mirror (Y (σ, φ))` (`neckPiece_mirror`). -/
noncomputable section
open Set Filter Topology Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip

theorem radiusSq_flip (x : Pl) : articlePregluingRadiusSq (flp x) = articlePregluingRadiusSq x := by simp [articlePregluingRadiusSq, SteklovLean.Realization.Flux.flip]

theorem halfAngle_flip (x : Pl) : articlePregluingHalfAngle (flp x) = -articlePregluingHalfAngle x := by
  unfold articlePregluingHalfAngle
  change (if 0 < -x.2 then Real.pi / 2 - Real.arctan (x.1 / -x.2) else if -x.2 < 0 then -(Real.pi / 2) - Real.arctan (x.1 / -x.2) else if 0 < x.1 then Real.arctan (-x.2 / x.1) else 0) = _
  rcases lt_trichotomy x.2 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (by linarith), if_pos h, div_neg, Real.arctan_neg]; ring
  · simp [h]
  · rw [if_neg (by linarith), if_pos (by linarith), if_pos h, div_neg, Real.arctan_neg]; ring

theorem halfAngle_abs {x : Pl} (hx : 0 ≤ x.1) : |articlePregluingHalfAngle x| ≤ Real.pi / 2 := by
  have a := Real.arctan_lt_pi_div_two
  have b := Real.neg_pi_div_two_lt_arctan
  have p := Real.pi_pos
  unfold articlePregluingHalfAngle
  split_ifs with h1 h2 h3
  · have := Real.arctan_nonneg.mpr (div_nonneg hx h1.le)
    exact abs_le.mpr ⟨by linarith [a (x.1 / x.2)], by linarith⟩
  · have := Real.arctan_le_zero.mpr (div_nonpos_of_nonneg_of_nonpos hx h2.le)
    exact abs_le.mpr ⟨by linarith, by linarith [b (x.1 / x.2)]⟩
  · exact abs_le.mpr ⟨by linarith [b (x.2 / x.1)], (a _).le⟩
  · rw [abs_zero]; positivity

theorem sphereCorrection_neg (σ φ : ℝ) : articleBridgeSphereCorrection σ (-φ) = articleBridgeSphereCorrection σ φ := by
  simp [articleBridgeSphereCorrection, articleBridgeHalfA, articleBridgeHalfE]

theorem factor_neg (χ : ℝ → ℝ) (a k σ φ : ℝ) : forcedFactor χ a k 0 σ (-φ) = forcedFactor χ a k 0 σ φ := by
  simp [forcedFactor, articleHalfBridgeXFactor, sphereCorrection_neg, forceHeight, forceAngle]

theorem factor_error (χ : ℝ → ℝ) (a k σ : ℝ) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) : |forcedFactor χ a k 0 σ φ - a * Real.cosh σ| ≤ a ^ 2 * (10 + |k| / 4) := by
  have h := raw_radius_error true a k σ φ fun _ => hφ
  have e : forcedFactor χ a k 0 σ φ = rawRadius true a k σ φ := by simp [forcedFactor, articleHalfBridgeXFactor, rawRadius, articleHalfBridgeRawHorizontalRadius, forceHeight, forceAngle]
  rwa [e]

theorem tailParam_neg (χ : ℝ → ℝ) (a k sign r φ : ℝ) : tailParam χ a k 0 sign r (-φ) = tailParam χ a k 0 sign r φ := by
  have e : (fun s => 0 ≤ sign * s ∧ forcedFactor χ a k 0 s (-φ) = r) = fun s => 0 ≤ sign * s ∧ forcedFactor χ a k 0 s φ = r := funext fun s => by rw [factor_neg]
  classical
  have key : ∀ P Q : ℝ → Prop, P = Q → (if h : ∃ s, P s then h.choose else 0) = if h : ∃ s, Q s then h.choose else 0 := by rintro P _ rfl; rfl
  exact key _ _ e

/-- The half bridge without force. -/
theorem forcedHalf_mirror (χ : ℝ → ℝ) (a k : ℝ) {B B' : ℝ → ℝ → ℝ} {σ φ : ℝ}
    (h : uncurry B' (flp (a * Real.cosh σ * Real.cos φ, a * Real.cosh σ * Real.sin φ)) = uncurry B (a * Real.cosh σ * Real.cos φ, a * Real.cosh σ * Real.sin φ)) :
    forcedHalf χ a k 0 B' σ (-φ) = mirrorIso (forcedHalf χ a k 0 B σ φ) := by
  have h' : B' (a * Real.cosh σ * Real.cos φ) (-(a * Real.cosh σ * Real.sin φ)) = B (a * Real.cosh σ * Real.cos φ) (a * Real.cosh σ * Real.sin φ) := h
  have f (φ : ℝ) : forceVector χ a 0 0 σ φ = 0 := by simp [forceVector, forceHeight, forceAngle]
  have two : 2 * -φ = -(2 * φ) := by ring
  unfold forcedHalf
  rw [f, f, add_zero, add_zero]
  ext i
  fin_cases i <;> simp [mirrorIso_apply, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, articleHalfBridgeRaw_coord0, articleHalfBridgeRaw_coord1, articleHalfBridgeRaw_coord2, Real.Angle.cos_coe, Real.Angle.sin_coe, sphereCorrection_neg, two, h'] <;> ring

/-- The numbers of a half bridge are small. -/
structure SmallHalf (a k ρ : ℝ) : Prop where
  a_pos : 0 < a
  a_le : 2 * a ≤ ρ
  error : a ^ 2 * (10 + |k| / 4) ≤ a

theorem tail_mirror {χ : ℝ → ℝ} {a k ρ : ℝ} (hs : SmallHalf a k ρ) {B B' : ℝ → ℝ → ℝ} (hB : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * ρ) ^ 2 → uncurry B' (flp x) = uncurry B x) (sign : ℝ) {x : Pl} (hx : 0 ≤ x.1)
    (hr : articlePregluingRadiusSq x ≤ (3 * ρ) ^ 2) : tailHeight χ a k 0 sign B' (flp x) = tailHeight χ a k 0 sign B x := by
  have ha := hs.a_pos
  have hρ : 0 < ρ := by linarith [hs.a_le]
  unfold tailHeight
  dsimp only
  rw [halfAngle_flip, radiusSq_flip, tailParam_neg]
  set φ := articlePregluingHalfAngle x
  set r := Real.sqrt (articlePregluingRadiusSq x)
  have r1 : r ≤ 3 * ρ := Real.sqrt_le_iff.mpr ⟨by positivity, hr⟩
  have c1 : a * Real.cosh (tailParam χ a k 0 sign r φ) ≤ 4 * ρ := by
    unfold tailParam
    split_ifs with H
    · have h1 := H.choose_spec.2
      have h2 := abs_le.mp ((factor_error χ a k H.choose (halfAngle_abs hx)).trans hs.error)
      change forcedFactor χ a k 0 H.choose φ = r at h1
      change -a ≤ forcedFactor χ a k 0 H.choose φ - _ ∧ _ at h2
      rw [h1] at h2
      linarith [h2.1, hs.a_le]
    · rw [Real.cosh_zero]; linarith [hs.a_le]
  rw [forcedHalf_mirror χ a k (hB _ ?_)]
  · rfl
  · have c0 : 0 ≤ a * Real.cosh (tailParam χ a k 0 sign r φ) := by have := Real.cosh_pos (tailParam χ a k 0 sign r φ); positivity
    have := Real.cos_sq_add_sin_sq φ
    calc (a * Real.cosh (tailParam χ a k 0 sign r φ) * Real.cos φ) ^ 2 + (a * Real.cosh (tailParam χ a k 0 sign r φ) * Real.sin φ) ^ 2 = (a * Real.cosh (tailParam χ a k 0 sign r φ)) ^ 2 := by linear_combination (a * Real.cosh (tailParam χ a k 0 sign r φ)) ^ 2 * this
      _ ≤ (4 * ρ) ^ 2 := pow_le_pow_left₀ c0 c1 2

theorem weight_flip (r₀ r₁ : ℝ) (x : Pl) : articlePregluingRadialWeight r₀ r₁ (flp x) = articlePregluingRadialWeight r₀ r₁ x := by
  unfold articlePregluingRadialWeight
  rw [radiusSq_flip]

theorem blend_mirror {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h01 : r₀ < r₁) {f f' g g' : Pl → ℝ} {x : Pl} (hf : articlePregluingRadiusSq x ≤ r₁ ^ 2 → f' (flp x) = f x) (hg : r₀ ^ 2 ≤ articlePregluingRadiusSq x → g' (flp x) = g x) :
    articlePregluingGraphBlend r₀ r₁ f' g' (flp x) = articlePregluingGraphBlend r₀ r₁ f g x := by
  have hd : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  unfold articlePregluingGraphBlend
  rw [weight_flip]
  rcases le_total (articlePregluingRadiusSq x) (r₀ ^ 2) with h | h
  · have w : articlePregluingRadialWeight r₀ r₁ x = 1 := by
      unfold articlePregluingRadialWeight
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), sub_zero]
    rw [w, hf (by linarith)]; ring
  · rw [hg h]
    rcases le_total (articlePregluingRadiusSq x) (r₁ ^ 2) with h' | h'
    · rw [hf h']
    · have w : articlePregluingRadialWeight r₀ r₁ x = 0 := by
        unfold articlePregluingRadialWeight
        rw [Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith)), sub_self]
      rw [w]; ring

/-- The three stages of the interpolation at mirrored half centres. -/
theorem interpolant_mirror {χ : ℝ → ℝ} {a k ρ : ℝ} (hs : SmallHalf a k ρ) {B B' : ℝ → ℝ → ℝ} (hB : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * ρ) ^ 2 → uncurry B' (flp x) = uncurry B x) {gap gap' : Pl → ℝ}
    (hg : ∀ x ∈ halfCollar ρ, gap' (flp x) = gap x) {outer outer' : ℝ → Pl → ℝ} (ho : ∀ s, ∀ x ∈ BridgeScale.halfAnnulus ρ, outer' s (flp x) = outer s x) (sign : ℝ) {x : Pl} (hx : 0 ≤ x.1)
    (hr : articlePregluingRadiusSq x ≤ (4 * ρ) ^ 2) : interpolant χ a k 0 ρ B' gap' outer' sign (flp x) = interpolant χ a k 0 ρ B gap outer sign x := by
  have ha := hs.a_pos
  have hρ : 0 < ρ := by linarith [hs.a_le]
  unfold interpolant articlePregluingThreeStageInterpolation
  refine blend_mirror hρ.le (by linarith) (fun h => tail_mirror hs hB sign hx (h.trans (by nlinarith))) fun h1 => ?_
  unfold articlePregluingOuterInterpolation
  refine blend_mirror (by positivity) (by linarith) (fun _ => ?_) fun h3 => ho sign x ⟨hx, ?_, ?_⟩
  · unfold articlePregluingPlateauGraph
    rw [hB x hr, hg x ⟨hx, h1, hr⟩]
  · exact Real.le_sqrt_of_sq_le h3
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, hr⟩

theorem radius_neg (χ : ℝ → ℝ) (a k : ℝ) (v : Pl) : neckRadius true χ a k 0 0 (flp v) = neckRadius true χ a k 0 0 v := by
  simp [neckRadius, rawRadius, articleHalfBridgeRawHorizontalRadius, SteklovLean.Realization.Flux.flip, sphereCorrection_neg, forceHeight, forceAngle]

/-- **Mirrored half bridges.** -/
theorem neckPiece_mirror {χ ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {a k ρ S : ℝ} (hs : SmallHalf a k ρ) (hS : 0 ≤ S - 1) (hS2 : 2 ≤ Real.cosh (S - 1)) {B B' : ℝ → ℝ → ℝ} (hB : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * ρ) ^ 2 → uncurry B' (flp x) = uncurry B x)
    {gap gap' : Pl → ℝ} (hg : ∀ x ∈ halfCollar ρ, gap' (flp x) = gap x) {outer outer' : ℝ → Pl → ℝ} (ho : ∀ s, ∀ x ∈ BridgeScale.halfAnnulus ρ, outer' s (flp x) = outer s x) {v : Pl} (hv : |v.2| ≤ Real.pi / 2)
    (hr : a * Real.cosh v.1 ≤ 3 * ρ) :
    neckPiece true χ ψ S a k 0 0 (uncurry B') (fun sign x => interpolant χ a k 0 ρ B' gap' outer' sign (x.re, x.im)) (flp v) =
      mirrorIso (neckPiece true χ ψ S a k 0 0 (uncurry B) (fun sign x => interpolant χ a k 0 ρ B gap outer sign (x.re, x.im)) v) := by
  have ha := hs.a_pos
  have hρ : 0 < ρ := by linarith [hs.a_le]
  have sq (R φ : ℝ) : (R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * Real.cos_sq_add_sin_sq φ
  have cv := Real.cosh_pos v.1
  have cc : 0 ≤ Real.cos v.2 := Real.cos_nonneg_of_mem_Icc (abs_le.mp hv)
  unfold neckPiece
  change (if |v.1| ≤ S - 1 then _ else _) = mirrorIso (if |v.1| ≤ S - 1 then _ else _)
  split_ifs with h
  · change sphereChart (forcedHalf χ a k 0 B' v.1 (-v.2)) = mirrorIso (sphereChart (forcedHalf χ a k 0 B v.1 v.2))
    rw [forcedHalf_mirror χ a k (hB _ ?_), mirrorIso_apply, mirrorIso_apply, SteklovLean.Realization.Flux.mirror_chart]
    dsimp only
    rw [sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · have e1 : flp v + endShift true χ ψ S a k 0 0 (flp v) = flp (v + endShift true χ ψ S a k 0 0 v) := by
      refine Prod.ext ?_ ?_
      · change v.1 + (1 - ψ (|v.1| - S)) * neckTurn true χ a k 0 0 (flp v) = v.1 + (1 - ψ (|v.1| - S)) * neckTurn true χ a k 0 0 v
        unfold neckTurn
        rw [radius_neg]
        rfl
      · change -v.2 + 0 = -(v.2 + 0); ring
    rw [e1]
    have w2 : (v + endShift true χ ψ S a k 0 0 v).2 = v.2 := add_zero v.2
    have w1 : a * Real.cosh (v + endShift true χ ψ S a k 0 0 v).1 ≤ 4 * ρ := by
      change a * Real.cosh (v.1 + (1 - ψ (|v.1| - S)) * neckTurn true χ a k 0 0 v) ≤ 4 * ρ
      obtain ⟨p0, p1⟩ := hψ (|v.1| - S)
      set t := 1 - ψ (|v.1| - S)
      have t0 : 0 ≤ t := by simp only [t]; linarith
      have t1 : t ≤ 1 := by simp only [t]; linarith
      have big : 2 ≤ Real.cosh v.1 := hS2.trans (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hS]; exact (not_le.mp h).le))
      have er : |neckRadius true χ a k 0 0 v - a * Real.cosh v.1| ≤ a := by
        have e : neckRadius true χ a k 0 0 v = rawRadius true a k v.1 v.2 := by simp [neckRadius, forceHeight, forceAngle]
        rw [e]
        exact (raw_radius_error true a k v.1 v.2 fun _ => hv).trans hs.error
      have er' := abs_le.mp er
      have ge : 1 ≤ neckRadius true χ a k 0 0 v / a := (one_le_div ha).mpr (by nlinarith)
      have tu : a * Real.cosh (v.1 + neckTurn true χ a k 0 0 v) ≤ 4 * ρ := by
        have s1 : |((SignType.sign v.1 : SignType) : ℝ)| = 1 := by
          have : v.1 ≠ 0 := by rintro h0; rw [h0, Real.cosh_zero] at big; norm_num at big
          rcases lt_or_gt_of_ne this with h | h
          · simp [sign_neg h]
          · simp [sign_pos h]
        have : Real.cosh (v.1 + neckTurn true χ a k 0 0 v) = neckRadius true χ a k 0 0 v / a := by
          unfold neckTurn
          rw [add_sub_cancel, ← Real.cosh_abs, abs_mul, s1, one_mul, Real.cosh_abs, Real.cosh_arcosh ge]
        rw [this, mul_div_cancel₀ _ ha.ne']
        linarith [er'.2, hs.a_le]
      have e : v.1 + t * neckTurn true χ a k 0 0 v = (1 - t) * v.1 + t * (v.1 + neckTurn true χ a k 0 0 v) := by ring
      have conv : |v.1 + t * neckTurn true χ a k 0 0 v| ≤ (1 - t) * |v.1| + t * |v.1 + neckTurn true χ a k 0 0 v| := by
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.mpr t1)]
      rcases le_total |v.1| |v.1 + neckTurn true χ a k 0 0 v| with q | q
      · exact (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (conv.trans (by nlinarith))) ha.le).trans tu
      · exact (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (conv.trans (by nlinarith))) ha.le).trans (hr.trans (by linarith))
    set w := v + endShift true χ ψ S a k 0 0 v
    have cw := Real.cosh_pos w.1
    have rr : ringC a (flp w) = ⟨(ringC a w).re, -(ringC a w).im⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [ringC, SteklovLean.Realization.Flux.flip]
    have inr := interpolant_mirror (χ := χ) hs hB hg ho (((SignType.sign v.1 : SignType) : ℝ)) (x := ((ringC a w).re, (ringC a w).im)) (by
      change 0 ≤ a * (Real.cosh w.1 * Real.cos w.2)
      rw [w2]; positivity) (by
      change (a * (Real.cosh w.1 * Real.cos w.2)) ^ 2 + (a * (Real.cosh w.1 * Real.sin w.2)) ^ 2 ≤ _
      rw [← mul_assoc, ← mul_assoc, sq]
      exact pow_le_pow_left₀ (by positivity) w1 2)
    unfold ringSurface
    simp only [ite_true]
    rw [mirrorIso_apply, ← SteklovLean.Realization.Flux.mirror_chart, rr]
    refine congrArg sphereChart ?_
    ext i
    fin_cases i
    · simp [BridgeCurvature.vec, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]
    · simp [BridgeCurvature.vec, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]
    · simp only [BridgeCurvature.vec, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]
      simpa [SteklovLean.Realization.Flux.flip] using inr


end Steklov.Realization.Nonlinear
