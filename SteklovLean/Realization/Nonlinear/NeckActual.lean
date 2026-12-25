module

public import SteklovLean.Realization.Finite.BridgeForceContact
public import SteklovLean.Realization.Nonlinear.NeckCutEstimate
public import SteklovLean.Realization.Nonlinear.StackingSheetNonlinear

@[expose] public section

/-! **The quadratic estimate for the necks as they occur on the surfaces**, for lem:nonlinear: the middle graph `B` is given on the matching disk and the interpolation `I` on `√t/2 ≤ r ≤ 3√t`, as in `neck_piece_actual`.
A half neck is exterior: in the middle by `forced_exterior`, at the cut because it is a graph over the half plane in the chart of the sphere. A full neck lies far from the ball; there the auxiliary geodesics are straight lines
and the remainder is invariant under translations, so the estimate at a fixed place applies. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem sqrt_tendsto_zero : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
  simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto

/-- **The half necks are exterior.** -/
theorem half_neck_exterior {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) (ψ : ℝ → ℝ) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a c k S : ℝ) (B : ℝ × ℝ → ℝ) (I : ℝ → ℂ → ℝ), 0 < a → a ≤ K * t → |c| ≤ K * a → |k| ≤ K → 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t →
      ∀ x ∈ neckInterior true S, 1 ≤ ‖neckPiece true χ ψ S a k 0 c B I x‖ := by
  have K0 : 0 < K := by linarith
  filter_upwards [self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / 10 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < min (1 / (K * (20 + K))) (1 / (8 * K * K)) by positivity))] with t ht small tt
  intro a c k S B I hp hat hbc hk hS hcut x hx
  change 0 < t at ht
  obtain ⟨t1, t2⟩ := lt_min_iff.mp (show t < _ from tt)
  rw [lt_div_iff₀ (by positivity)] at t1 t2
  have hx2 : |x.2| < Real.pi / 2 := hx.2 rfl
  unfold neckPiece
  split_ifs with q
  · have c1 : a * (10 + |k| / 4) ≤ 1 / 2 := by
      calc a * (10 + |k| / 4) ≤ K * t * (10 + K / 4) := by gcongr
        _ ≤ _ := by nlinarith [mul_pos K0 ht, mul_pos (mul_pos K0 K0) ht]
    have c2 : |c| ≤ 1 / 8 := hbc.trans ((mul_le_mul_of_nonneg_left hat K0.le).trans (by linarith))
    have c3 : a * Real.cosh x.1 < 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; linarith [hx.1] : |x.1| ≤ |S|)) hp.le
      linarith
    exact (forced_exterior hc he hs hn hm hp c1 c2 (fun u v => B (u, v)) c3 hx2).le
  · change 1 ≤ ‖sphereChart _‖
    refine sphereChart_exterior ?_
    have e : (x + endShift true χ ψ S a k 0 c x).2 = x.2 := add_zero x.2
    have h : 0 ≤ (ringC a (x + endShift true χ ψ S a k 0 c x)).re := by
      change 0 ≤ a * (Real.cosh _ * Real.cos (x + endShift true χ ψ S a k 0 c x).2)
      rw [e]
      exact mul_nonneg hp.le (mul_nonneg (Real.cosh_pos _).le (Real.cos_pos_of_mem_Ioo (abs_lt.mp hx2)).le)
    simpa [BridgeCurvature.vec] using h

/-- **The neck on the surface is the neck of the estimate.** -/
theorem neckPiece_actual_eq {half : Bool} {χ ψ : ℝ → ℝ} {t a b c k S : ℝ} {B B' : ℝ × ℝ → ℝ} {v : ℂ → ℝ} {I F : ℝ → ℂ → ℝ} (hp : 0 < a) (hS : 0 < S) (S1 : 1 ≤ S) (hcut : a * Real.cosh S = 5 / 2 * Real.sqrt t) (ht : 0 < t)
    (eB : EqOn B B' (closedBall 0 (4 * Real.sqrt t))) (tail : NeckTails half χ (Real.sqrt t) a k b c B' F)
    (hI : ∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail half χ (Real.sqrt t) a k b c sign B' F → IsBridgeTail half χ (Real.sqrt t / 2) a k b c sign B' F →
        ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (half = true → 0 < x.re) →
          I sign x = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x) {x : ℝ × ℝ} (hx : half = true → |x.2| < Real.pi / 2)
    (ring : S - 1 < |x.1| → Real.sqrt t / 2 < ‖ringC a (x + endShift half χ ψ S a k b c x)‖ ∧ ‖ringC a (x + endShift half χ ψ S a k b c x)‖ < 3 * Real.sqrt t) :
    neckPiece half χ ψ S a k b c B I x = neckPiece half χ ψ S a k b c B' (fun sign => physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) (F sign) (fun x => pull B' x + sign * v x)) x := by
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  by_cases q : |x.1| ≤ S - 1
  · simp only [neckPiece, ite_eq_left q]
    have h4 : a * Real.cosh x.1 ≤ 4 * Real.sqrt t := by
      have := mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; linarith : |x.1| ≤ |S|)) hp.le
      linarith
    have h5 := rawPoint_congr' half (k := k) x (eB (mem_closedBall_zero_iff.mpr ((InitialError.foot_norm hp x).trans h4)))
    unfold forcedBridge
    rw [h5]
  · simp only [neckPiece, ite_eq_right q]
    have q := not_le.mp q
    have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; linarith
    have hsg : |((SignType.sign x.1 : SignType) : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne x0 with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    obtain ⟨n1, n2⟩ := ring q
    have e := hI _ hsg _ (tail _ hsg).1 (tail _ hsg).2 (ringC a (x + endShift half χ ψ S a k b c x)) n1.le n2.le fun hh => by
      have f2 : (x + endShift half χ ψ S a k b c x).2 = x.2 := add_zero x.2
      have := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hx hh))
      change 0 < a * (Real.cosh _ * Real.cos (x + endShift half χ ψ S a k b c x).2)
      rw [f2]
      exact mul_pos hp (mul_pos (Real.cosh_pos _) this)
    simp only [ringSurface, e]

/-- **The remainder is invariant under translations in the straight region.** -/
theorem chartRemainder_shift {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (hη : 0 < η)
    {Y : ℝ × ℝ → ExteriorAmbient} {P P' : ExteriorAmbient} {R : ℝ} (hR : 0 < R) {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hY : ContinuousAt Y p)
    (h : ∀ᶠ q in 𝓝 p, 13 / 4 < ‖P + Y q‖ ∧ 13 / 4 < ‖P' + Y q‖ ∧ crossOf (fderiv ℝ Y q) ≠ 0 ∧ (|w q| < η ∧ |w q| < 1 / 32) ∧ |R⁻¹ * w q| < η ∧ |R⁻¹ * w q| < 1 / 32) :
    Nonlinear.chartRemainder β (fun q => P + Y q) R w p = Nonlinear.chartRemainder β (fun q => P' + Y q) R w p := by
  let P₀ : ExteriorAmbient := -(R⁻¹ • Y p) + EuclideanSpace.single 0 10
  have far : ∀ᶠ q in 𝓝 p, 13 / 4 < ‖P₀ + R⁻¹ • Y q‖ := by
    have c : ContinuousAt (fun q => ‖P₀ + R⁻¹ • Y q‖) p := (continuousAt_const.add (hY.const_smul R⁻¹)).norm
    refine c.eventually (lt_mem_nhds ?_)
    have e : P₀ + R⁻¹ • Y p = EuclideanSpace.single 0 10 := by simp only [P₀]; abel
    change 13 / 4 < ‖P₀ + R⁻¹ • Y p‖
    rw [e, PiLp.norm_single]
    norm_num
  have n (A : ExteriorAmbient) (q : ℝ × ℝ) (hq : crossOf (fderiv ℝ Y q) ≠ 0) : ‖chartNormal (fun q => A + Y q) q‖ = 1 := by
    rw [chartNormal, fderiv_const_add, unitCross, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  have key (A : ExteriorAmbient) (hA : ∀ᶠ q in 𝓝 p, 13 / 4 < ‖A + Y q‖) :
      Nonlinear.chartRemainder β (fun q => A + Y q) R w p = R * Nonlinear.chartRemainder β (fun q => P₀ + R⁻¹ • Y q) 1 (fun q => R⁻¹ * w q) p := by
    have := chartRemainder_homothety (X := fun q => A + Y q) (P := A) (P' := P₀) fl hV hR (w := w) (p := p) (by
      filter_upwards [h, hA, far] with q ⟨_, _, a3, a4, a5⟩ b f
      exact ⟨b, by rw [add_sub_cancel_left]; exact f, n A q a3, a4, a5⟩) hη
    simpa only [add_sub_cancel_left] using this
  rw [key P (h.mono fun q hq => hq.1), key P' (h.mono fun q hq => hq.2.1)]

theorem norm_cat_le (σ φ : ℝ) : ‖cat σ φ‖ ≤ 2 * Real.cosh σ := by
  have h1 : ‖cat σ φ‖ ^ 2 = Real.cosh σ ^ 2 + σ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, cat, vec_inner]
    linear_combination Real.cosh σ ^ 2 * Real.sin_sq_add_cos_sq φ
  have h2 : |σ| ≤ Real.cosh σ := by
    rw [← Real.cosh_abs]
    have := Real.self_le_sinh_iff.mpr (abs_nonneg σ)
    linarith [Real.sinh_lt_cosh |σ|]
  have h3 := sq_le_sq' (by linarith [abs_nonneg σ, Real.cosh_pos σ]) h2
  rw [sq_abs] at h3
  exact le_of_sq_le_sq (by rw [h1]; nlinarith) (by linarith [Real.cosh_pos σ])


end Steklov.Realization.Nonlinear
