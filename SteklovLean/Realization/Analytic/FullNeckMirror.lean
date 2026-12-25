module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckPiece
public import SteklovLean.Realization.Flux.HalfBase

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.FreeBoundary
end SteklovLean.Realization.Finite.FreeBoundary

@[expose] public section

/-! **Mirrored full bridges.** If the middle graphs, the gap functions and the outer heights of two full bridges are carried to each other by `y ↦ -y`, the waists and the radial forces agree and the angular forces are opposite, then the bridges are mirror
images: `Y' (σ, -φ) = mirror (Y (σ, φ))` (`fullNeckPiece_mirror`). -/
noncomputable section
open Set Filter Topology Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField
namespace Steklov.Realization.Analytic
open Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror

theorem radiusSq_flp (x : Pl) : articlePregluingRadiusSq (flp x) = articlePregluingRadiusSq x := by simp [articlePregluingRadiusSq, SteklovLean.Realization.Flux.flip]

theorem fullAngle_flp (x : Pl) : fullAngle (flp x) = -fullAngle x := by
  have e : (⟨(flp x).1, (flp x).2⟩ : ℂ) = (starRingEnd ℂ) ⟨x.1, x.2⟩ := Complex.ext rfl rfl
  unfold fullAngle
  rw [e, Complex.arg_conj_coe_angle]

theorem cos_two_neg (φ : Real.Angle) : Real.Angle.cos (2 • -φ) = Real.Angle.cos (2 • φ) := by rw [smul_neg, Real.Angle.cos_neg]

theorem radialCoefficient_neg (a k σ : ℝ) (φ : Real.Angle) : articleFullBridgeRadialCoefficient a k σ (-φ) = articleFullBridgeRadialCoefficient a k σ φ := by
  unfold articleFullBridgeRadialCoefficient
  rw [cos_two_neg]

theorem fullRadius_neg (χ : ℝ → ℝ) (a k b c σ : ℝ) (φ : Real.Angle) : fullRadius χ a k b (-c) (σ, -φ) = fullRadius χ a k b c (σ, φ) := by
  simp [fullRadius, radialCoefficient_neg]

theorem fullCut_neg (χ : ℝ → ℝ) (a k b c d r : ℝ) (φ : Real.Angle) : fullCut χ a k b (-c) d r (-φ) = fullCut χ a k b c d r φ := by
  have e : (fun t : ℝ => 0 ≤ d * t ∧ fullRadius χ a k b (-c) (t, -φ) = r) = fun t => 0 ≤ d * t ∧ fullRadius χ a k b c (t, φ) = r := funext fun t => by rw [fullRadius_neg]
  classical
  have key : ∀ P Q : ℝ → Prop, P = Q → (if h : ∃ s, P s then h.choose else 0) = if h : ∃ s, Q s then h.choose else 0 := by rintro P _ rfl; rfl
  exact key _ _ e

/-- The full bridge at the reflected angle. -/
theorem fullPoint_mirror (χ : ℝ → ℝ) (a k b c : ℝ) {B B' : ℝ → ℝ → ℝ} {σ : ℝ} {φ : Real.Angle}
    (h : B' (a * Real.cosh σ * φ.cos) (-(a * Real.cosh σ * φ.sin)) = B (a * Real.cosh σ * φ.cos) (a * Real.cosh σ * φ.sin)) :
    BridgeScale.fullPoint χ a k b (-c) B' (σ, -φ) = Mir (BridgeScale.fullPoint χ a k b c B (σ, φ)) := by
  have e (c : ℝ) (B : ℝ → ℝ → ℝ) (φ : Real.Angle) : BridgeScale.fullPoint χ a k b c B (σ, φ) = articleBridgeCatenoid a σ φ + B (articleBridgeCatenoid a σ φ 0) (articleBridgeCatenoid a σ φ 1) • (EuclideanSpace.single 2 1 : E3) +
      ((1 / 4 : ℝ) * k * a ^ 2 * Real.tanh σ * Real.Angle.cos (2 • φ)) • articleBridgeNormal σ φ + (forceW χ σ * (4 * Real.pi * a * (b * φ.cos + c * φ.sin))) • articleBridgeNormal σ φ := rfl
  rw [e, e, cos_two_neg]
  ext i
  fin_cases i <;> simp [SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, h] <;> ring

/-- The numbers of a full bridge are small. -/
structure SmallFull (χ : ℝ → ℝ) (a k b c ρ : ℝ) : Prop where
  a_pos : 0 < a
  a_le : 2 * a ≤ ρ
  error : ∀ σ : ℝ, ∀ φ : Real.Angle, |fullRadius χ a k b c (σ, φ) - a * Real.cosh σ| ≤ a

theorem fullTail_mirror {χ : ℝ → ℝ} {a k b c ρ : ℝ} (hs : SmallFull χ a k b c ρ) {B B' : ℝ → ℝ → ℝ} (hB : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * ρ) ^ 2 → uncurry B' (flp x) = uncurry B x) (sign : ℝ) {x : Pl}
    (hr : articlePregluingRadiusSq x ≤ (3 * ρ) ^ 2) : fullTailHeight χ a k b (-c) sign B' (flp x) = fullTailHeight χ a k b c sign B x := by
  have ha := hs.a_pos
  have hρ : 0 < ρ := by linarith [hs.a_le]
  unfold fullTailHeight
  rw [radiusSq_flp, fullAngle_flp, fullCut_neg]
  set φ := fullAngle x
  set r := Real.sqrt (articlePregluingRadiusSq x)
  have hr3 : r ≤ 3 * ρ := Real.sqrt_le_iff.mpr ⟨by positivity, hr⟩
  set s := fullCut χ a k b c sign r φ
  have hs' : a * Real.cosh s ≤ 4 * ρ := by
    by_cases h : ∃ t : ℝ, 0 ≤ sign * t ∧ fullRadius χ a k b c (t, φ) = r
    · have e : fullRadius χ a k b c (s, φ) = r := by
        simp only [s, fullCut, dite_eq_left h]
        exact h.choose_spec.2
      have := (abs_le.mp (hs.error s φ)).1
      rw [e] at this
      linarith [hs.a_le]
    · have e : s = 0 := by simp only [s, fullCut, dite_eq_right h]
      rw [e, Real.cosh_zero]
      linarith [hs.a_le]
  have c0 : 0 < Real.cosh s := Real.cosh_pos s
  rw [fullPoint_mirror (B := B) χ a k b c (hB (a * Real.cosh s * φ.cos, a * Real.cosh s * φ.sin) (by
    have e : (a * Real.cosh s * φ.cos) ^ 2 + (a * Real.cosh s * φ.sin) ^ 2 = (a * Real.cosh s) ^ 2 := by linear_combination (a * Real.cosh s) ^ 2 * Real.Angle.cos_sq_add_sin_sq φ
    dsimp only
    rw [e]
    exact pow_le_pow_left₀ (by positivity) hs' 2))]
  simp [SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]

theorem radialWeight_flp (r₀ r₁ : ℝ) (x : Pl) : articlePregluingRadialWeight r₀ r₁ (flp x) = articlePregluingRadialWeight r₀ r₁ x := by
  unfold articlePregluingRadialWeight
  rw [radiusSq_flp]

theorem graphBlend_flp {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h01 : r₀ < r₁) {f f' g g' : Pl → ℝ} {x : Pl} (hf : articlePregluingRadiusSq x ≤ r₁ ^ 2 → f' (flp x) = f x) (hg : r₀ ^ 2 ≤ articlePregluingRadiusSq x → g' (flp x) = g x) :
    articlePregluingGraphBlend r₀ r₁ f' g' (flp x) = articlePregluingGraphBlend r₀ r₁ f g x := by
  have hd : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  unfold articlePregluingGraphBlend
  rw [radialWeight_flp]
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

/-- The three stages of the interpolation at mirrored full centres. -/
theorem fullInterpolant_mirror {χ : ℝ → ℝ} {a k b c ρ : ℝ} (hs : SmallFull χ a k b c ρ) {B B' : ℝ → ℝ → ℝ} (hB : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * ρ) ^ 2 → uncurry B' (flp x) = uncurry B x) {gap gap' : Pl → ℝ}
    (hg : ∀ x ∈ fullAnnulus ρ, gap' (flp x) = gap x) {outer outer' : ℝ → Pl → ℝ} (ho : ∀ s, ∀ x ∈ fullAnnulus ρ, outer' s (flp x) = outer s x) (sign : ℝ) {x : Pl}
    (hr : articlePregluingRadiusSq x ≤ (4 * ρ) ^ 2) : fullInterpolant χ a k b (-c) ρ B' gap' outer' sign (flp x) = fullInterpolant χ a k b c ρ B gap outer sign x := by
  have ha := hs.a_pos
  have hρ : 0 < ρ := by linarith [hs.a_le]
  unfold fullInterpolant articlePregluingThreeStageInterpolation
  refine graphBlend_flp hρ.le (by linarith) (fun h => fullTail_mirror hs hB sign (h.trans (by nlinarith))) fun h1 => ?_
  unfold articlePregluingOuterInterpolation
  refine graphBlend_flp (by positivity) (by linarith) (fun _ => ?_) fun h3 => ho sign x ⟨h1, hr⟩
  unfold articlePregluingPlateauGraph
  rw [hB x hr, hg x ⟨h1, hr⟩]

theorem neckRadius_full (χ : ℝ → ℝ) (a k b c : ℝ) (v : Pl) : neckRadius false χ a k b c v = fullRadius χ a k b c (v.1, (v.2 : Real.Angle)) := by
  simp [neckRadius, rawRadius, fullRadius, forceHeight, forceAngle]

theorem forcedBridge_full (χ : ℝ → ℝ) (a k b c : ℝ) (B : Pl → ℝ) (v : Pl) : forcedBridge false χ a k b c B v = BridgeScale.fullPoint χ a k b c (Function.curry B) (v.1, (v.2 : Real.Angle)) := by
  simp [forcedBridge, rawPoint, forceVector, BridgeScale.fullPoint, forceHeight, forceAngle]
  rfl

theorem neckRadius_flp (χ : ℝ → ℝ) (a k b c : ℝ) (v : Pl) : neckRadius false χ a k b (-c) (flp v) = neckRadius false χ a k b c v := by
  rw [neckRadius_full, neckRadius_full]
  change fullRadius χ a k b (-c) (v.1, ((-v.2 : ℝ) : Real.Angle)) = _
  rw [Real.Angle.coe_neg, fullRadius_neg]

/-- **Mirrored full bridges.** -/
theorem fullNeckPiece_mirror {χ ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {a k b c ρ S : ℝ} (hs : SmallFull χ a k b c ρ) (hS : 0 ≤ S - 1) (hS2 : 2 ≤ Real.cosh (S - 1)) {B B' : Pl → ℝ}
    (hB : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * ρ) ^ 2 → B' (flp x) = B x) {gap gap' : Pl → ℝ} (hg : ∀ x ∈ fullAnnulus ρ, gap' (flp x) = gap x) {outer outer' : ℝ → Pl → ℝ}
    (ho : ∀ s, ∀ x ∈ fullAnnulus ρ, outer' s (flp x) = outer s x) {v : Pl} (hr : a * Real.cosh v.1 ≤ 3 * ρ) :
    neckPiece false χ ψ S a k b (-c) B' (fun sign x => fullInterpolant χ a k b (-c) ρ (Function.curry B') gap' outer' sign (x.re, x.im)) (flp v) =
      Mir (neckPiece false χ ψ S a k b c B (fun sign x => fullInterpolant χ a k b c ρ (Function.curry B) gap outer sign (x.re, x.im)) v) := by
  have ha := hs.a_pos
  have hρ : 0 < ρ := by linarith [hs.a_le]
  have hB' : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * ρ) ^ 2 → uncurry (Function.curry B') (flp x) = uncurry (Function.curry B) x := hB
  have sq (R φ : ℝ) : (R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * Real.cos_sq_add_sin_sq φ
  have cv := Real.cosh_pos v.1
  unfold neckPiece
  change (if |v.1| ≤ S - 1 then _ else _) = Mir (if |v.1| ≤ S - 1 then _ else _)
  split_ifs with h
  · rw [forcedBridge_full, forcedBridge_full]
    change BridgeScale.fullPoint χ a k b (-c) (Function.curry B') (v.1, ((-v.2 : ℝ) : Real.Angle)) = _
    rw [Real.Angle.coe_neg]
    refine fullPoint_mirror χ a k b c ?_
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe]
    refine hB (a * Real.cosh v.1 * Real.cos v.2, a * Real.cosh v.1 * Real.sin v.2) ?_
    dsimp only
    rw [sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · have e1 : flp v + endShift false χ ψ S a k b (-c) (flp v) = flp (v + endShift false χ ψ S a k b c v) := by
      refine Prod.ext ?_ ?_
      · change v.1 + (1 - ψ (|v.1| - S)) * neckTurn false χ a k b (-c) (flp v) = v.1 + (1 - ψ (|v.1| - S)) * neckTurn false χ a k b c v
        unfold neckTurn
        rw [neckRadius_flp]
        rfl
      · change -v.2 + 0 = -(v.2 + 0); ring
    rw [e1]
    have w1 : a * Real.cosh (v + endShift false χ ψ S a k b c v).1 ≤ 4 * ρ := by
      change a * Real.cosh (v.1 + (1 - ψ (|v.1| - S)) * neckTurn false χ a k b c v) ≤ 4 * ρ
      obtain ⟨p0, p1⟩ := hψ (|v.1| - S)
      set t := 1 - ψ (|v.1| - S)
      have t0 : 0 ≤ t := by simp only [t]; linarith
      have t1 : t ≤ 1 := by simp only [t]; linarith
      have big : 2 ≤ Real.cosh v.1 := hS2.trans (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hS]; exact (not_le.mp h).le))
      have er' : |neckRadius false χ a k b c v - a * Real.cosh v.1| ≤ a := neckRadius_full χ a k b c v ▸ hs.error v.1 v.2
      replace er' := abs_le.mp er'
      have ge : 1 ≤ neckRadius false χ a k b c v / a := (one_le_div ha).mpr (by nlinarith)
      have tu : a * Real.cosh (v.1 + neckTurn false χ a k b c v) ≤ 4 * ρ := by
        have s1 : |((SignType.sign v.1 : SignType) : ℝ)| = 1 := by
          have : v.1 ≠ 0 := by rintro h0; rw [h0, Real.cosh_zero] at big; norm_num at big
          rcases lt_or_gt_of_ne this with h | h
          · simp [sign_neg h]
          · simp [sign_pos h]
        have : Real.cosh (v.1 + neckTurn false χ a k b c v) = neckRadius false χ a k b c v / a := by
          unfold neckTurn
          rw [add_sub_cancel, ← Real.cosh_abs, abs_mul, s1, one_mul, Real.cosh_abs, Real.cosh_arcosh ge]
        rw [this, mul_div_cancel₀ _ ha.ne']
        linarith [er'.2, hs.a_le]
      have e : v.1 + t * neckTurn false χ a k b c v = (1 - t) * v.1 + t * (v.1 + neckTurn false χ a k b c v) := by ring
      have conv : |v.1 + t * neckTurn false χ a k b c v| ≤ (1 - t) * |v.1| + t * |v.1 + neckTurn false χ a k b c v| := by
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.mpr t1)]
      rcases le_total |v.1| |v.1 + neckTurn false χ a k b c v| with q | q
      · exact (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (conv.trans (by nlinarith))) ha.le).trans tu
      · exact (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (conv.trans (by nlinarith))) ha.le).trans (hr.trans (by linarith))
    set w := v + endShift false χ ψ S a k b c v
    have cw := Real.cosh_pos w.1
    have rr : ringC a (flp w) = ⟨(ringC a w).re, -(ringC a w).im⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [ringC, SteklovLean.Realization.Flux.flip]
    have inr := fullInterpolant_mirror (χ := χ) hs hB' hg ho (((SignType.sign v.1 : SignType) : ℝ)) (x := ((ringC a w).re, (ringC a w).im)) (by
      change (a * (Real.cosh w.1 * Real.cos w.2)) ^ 2 + (a * (Real.cosh w.1 * Real.sin w.2)) ^ 2 ≤ _
      rw [← mul_assoc, ← mul_assoc, sq]
      exact pow_le_pow_left₀ (by positivity) w1 2)
    unfold ringSurface
    simp only [Bool.false_eq_true, ite_false]
    rw [rr]
    ext i
    fin_cases i
    · simp [BridgeCurvature.vec, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]
    · simp [BridgeCurvature.vec, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]
    · simp only [BridgeCurvature.vec, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]
      simpa [SteklovLean.Realization.Flux.flip] using inr


end Steklov.Realization.Analytic
