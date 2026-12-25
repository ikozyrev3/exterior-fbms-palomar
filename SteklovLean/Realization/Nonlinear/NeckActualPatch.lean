module

public import SteklovLean.Realization.Nonlinear.NeckActual
public import SteklovLean.Realization.Nonlinear.NeckEstimate

@[expose] public section

/-! **The hypothesis of `full_neck_quadratic` and `half_neck_quadratic` for the necks as they occur on the surfaces**, for lem:nonlinear. `half_neck_patchwise`: half necks, placed by an isometry. `far_neck_patchwise`: full necks with the
centre at distance at least `12` from the origin, uniformly in the centre. The constants are chosen before the scale. -/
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

/-- The metric does not depend on the weight. -/
theorem gdet_entries (X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w w' : Fin 6 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : gdet (entries X w p) = gdet (entries X w' p) := rfl

/-- **The half necks.** -/
theorem half_neck_patchwise {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a c k s η S : ℝ) (B B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ) (I : ℝ → ℂ → ℝ), 0 < a → a ≤ K * t → |(0 : ℝ)| + |c| ≤ K * a →
      EqOn B B' (closedBall 0 (4 * Real.sqrt t)) → MiddleGraph true α K r₀ k s η B' →
      MemScaledHolder (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail true a x + ((0 : ℝ) * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail true a x + ((0 : ℝ) * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      (∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail true χ (Real.sqrt t) a k (0 : ℝ) c sign B' F → IsBridgeTail true χ (Real.sqrt t / 2) a k (0 : ℝ) c sign B' F →
        ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (true = true → 0 < x.re) →
          I sign x = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x) →
      0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t → ∀ Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient,
        PatchwiseQuadratic true β S a α ρ C fun x => 0 + Q (neckPiece true χ ψ S a k 0 c B I x) := by
  obtain ⟨C₁, hC₁, close⟩ := neck_piece_close hc he hs hn hm hψ h0 h1 hM hK hr₀ true ha ha1
  obtain ⟨ρ, C, hρ, hC, main⟩ := neck_remainder hc he hs hn hm hψ h0 h1 hM hK hr₀ zero_le_one true ha ha1 fl hβ hV
  refine ⟨ρ, C, hρ, hC, ?_⟩
  filter_upwards [close, main, half_neck_exterior hc he hs hn hm ψ hK, self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / (40 * K) by positivity))] with t close main ext ht small
  intro a c k s η S B B' v I hp hat hbc eB mid mQ nQ hI hS hcut Q x₀ D hx₀ hD hDc hDb hDN w w' m m' e hw hw' hm0 hm0' he0 hmρ hmρ' jw jw' jd
  change 0 < t at ht
  rw [lt_div_iff₀ (by positivity)] at small
  obtain ⟨-, S4⟩ := cut_far ht hK hat hS hcut small
  obtain ⟨F, tail, bd⟩ := close a 0 c k s η S B' v hp hat hbc mid mQ nQ hS hcut
  have hDR (x) (hx : x ∈ D) : |x.1| < S + 1 / 8 ∧ (true = true → |x.2| < Real.pi / 2) := ⟨by linarith [(hDN hx).1], (hDN hx).2⟩
  obtain ⟨-, b2⟩ := bd x₀ D hx₀ hD (hDb.trans (ball_subset_ball (by norm_num))) hDR
  have eq (x) (hx : x ∈ D) := neckPiece_actual_eq (I := I) (ψ := ψ) hp hS (by linarith) hcut ht eB tail hI (hDR x hx).2 (b2 x hx)
  have hc' : |c| ≤ K * a := (le_add_of_nonneg_left (abs_nonneg _)).trans hbc
  have R := main a 0 c k s η S B' v hp hat hbc mid mQ nQ hS hcut F tail x₀ D hx₀ hD hDc hDb hDR 0 Q (by rw [zero_add, LinearIsometryEquiv.norm_map]; simp [bridgeCentre, sphereChartXAxis])
    (fun x hx => by
      change 1 ≤ ‖0 + Q _‖
      rw [zero_add, LinearIsometryEquiv.norm_map]
      exact ext a c k S B' _ hp hat hc' (mid.coeff hr₀).1 hS hcut x (hDN hx)) w w' m m' e hw hw' hm0 hm0' he0 hmρ hmρ' jw jw' jd
  refine R.congr fun p hp' => ?_
  have ger := show (fun x => 0 + Q (neckPiece true χ ψ S a k 0 c B I x)) =ᶠ[𝓝 p] _ by filter_upwards [hD.mem_nhds hp'] with q hq using congrArg (fun z => 0 + Q z) (eq q hq)
  rw [chartRemainder_congr_chart ger, chartRemainder_congr_chart ger]

/-- **The full necks far from the ball.** -/
theorem far_neck_patchwise {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hη : 0 < η₀) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c k s η S : ℝ) (B B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ) (I : ℝ → ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a →
      EqOn B B' (closedBall 0 (4 * Real.sqrt t)) → MiddleGraph false α K r₀ k s η B' →
      MemScaledHolder (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail false a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail false a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      (∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail false χ (Real.sqrt t) a k b c sign B' F → IsBridgeTail false χ (Real.sqrt t / 2) a k b c sign B' F →
        ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (false = true → 0 < x.re) →
          I sign x = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x) →
      0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t → ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), 12 ≤ ‖P‖ →
        PatchwiseQuadratic false β S a α ρ C fun x => P + Q (neckPiece false χ ψ S a k b c B I x) := by
  obtain ⟨C₁, hC₁, close⟩ := neck_piece_close hc he hs hn hm hψ h0 h1 hM hK hr₀ false ha ha1
  obtain ⟨ε₁, _, hε₁, _, imm⟩ := near_catenoid_omega hC₁
  obtain ⟨ρ, C, hρ, hC, main⟩ := neck_remainder hc he hs hn hm hψ h0 h1 hM hK hr₀ (show (0 : ℝ) ≤ 12 by norm_num) false ha ha1 fl hβ hV
  let ρ' := min ρ (min (η₀ / 2) (1 / 64))
  have hρ' : 0 < ρ' := by positivity
  have r1 : ρ' ≤ ρ := min_le_left _ _
  have r2 : ρ' ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ' ≤ 1 / 64 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ', C, hρ', hC, ?_⟩
  filter_upwards [close, main, self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / (40 * K) by positivity)),
    sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < min (min (ε₁ / 8) (1 / 40)) (1 / (128 * (C₁ + 1))) by positivity))] with t close main ht small small2
  intro a b c k s η S B B' v I hp hat hbc eB mid mQ nQ hI hS hcut P Q hP x₀ D hx₀ hD hDc hDb hDN w w' m m' e hw hw' hm0 hm0' he0 hmρ hmρ' jw jw' jd
  change 0 < t at ht
  rw [lt_div_iff₀ (by positivity)] at small
  obtain ⟨s12, s3⟩ := lt_min_iff.mp small2
  obtain ⟨s1, s2⟩ := lt_min_iff.mp s12
  rw [lt_div_iff₀ (by positivity)] at s3
  obtain ⟨-, S4⟩ := cut_far ht hK hat hS hcut small
  have sq := Real.sqrt_nonneg t
  rcases D.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  have nr {y : ℝ × ℝ} (h : y ∈ D) : |y.1 - x₀.1| < 1 / 32 := by rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_left _ _) (hDb h)
  set r := a * Real.cosh x₀.1 with hr
  have r0 : 0 < r := mul_pos hp (Real.cosh_pos _)
  have r8 : r ≤ 8 * Real.sqrt t := by
    have h2 : |x₀.1| ≤ S + 1 / 32 := by
      have := abs_sub_abs_le_abs_sub x₀.1 p₀.1
      rw [abs_sub_comm] at this
      linarith [nr hp₀, (hDN hp₀).1]
    have h3 : Real.cosh x₀.1 ≤ Real.cosh (S + 1 / 32) := Real.cosh_le_cosh.mpr (by rwa [abs_of_pos (by linarith : 0 < S + 1 / 32)])
    have h4 : Real.cosh (S + 1 / 32) ≤ 3 * Real.cosh S := by
      have e1 : Real.exp (1 / 32) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 32 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
      rw [← Real.cosh_add_sinh] at e1
      rw [Real.cosh_add]
      have e2 := (Real.sinh_lt_cosh S).le
      have e3 : 0 ≤ Real.sinh (1 / 32) := Real.sinh_nonneg_iff.mpr (by norm_num)
      nlinarith [Real.cosh_pos S]
    have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hp.le
    rw [hr]; linarith
  have rone : r ≤ 1 := by linarith
  obtain ⟨F, tail, bd⟩ := close a b c k s η S B' v hp hat hbc mid mQ nQ hS hcut
  have hDR (x) (hx : x ∈ D) : |x.1| < S + 1 / 8 ∧ (false = true → |x.2| < Real.pi / 2) := ⟨by linarith [(hDN hx).1], (hDN hx).2⟩
  obtain ⟨b1, b2⟩ := bd x₀ D hx₀ hD (hDb.trans (ball_subset_ball (by norm_num))) hDR
  have eq (x) (hx : x ∈ D) := neckPiece_actual_eq (I := I) (ψ := ψ) hp hS (by linarith) hcut ht eB tail hI (hDR x hx).2 (b2 x hx)
  set Y := neckPiece false χ ψ S a k b c B' (fun sign => physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) (F sign) (fun x => pull B' x + sign * v x)) with hY
  -- the neck is small, continuous and immersed
  have cen : bridgeCentre false = 0 := rfl
  have near (x) (hx : x ∈ D) : ‖Y x‖ ≤ 1 := by
    have h1 := b1.bound 0 (by norm_num) x hx
    rw [norm_iteratedFDeriv_zero, cen, zero_add, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0] at h1
    have h2 : ‖a • cat x.1 x.2‖ ≤ 5 * Real.sqrt t := by
      rw [norm_smul, Real.norm_of_nonneg hp.le]
      have h3 := mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; exact (hDN hx).1.le : |x.1| ≤ |S|)) hp.le
      have h4 := mul_le_mul_of_nonneg_left (norm_cat_le x.1 x.2) hp.le
      linarith
    have h5 : r * (C₁ * r) ≤ 1 / 16 := by
      calc r * (C₁ * r) ≤ 1 * (C₁ * (8 * Real.sqrt t)) := by gcongr
        _ ≤ _ := by nlinarith
    have h6 := norm_add_le (Y x - a • cat x.1 x.2) (a • cat x.1 x.2)
    rw [sub_add_cancel] at h6
    linarith
  have cont (x) (hx : x ∈ D) : ContinuousAt Y x := by
    have h1 := (b1.smooth.contDiffAt (hD.mem_nhds hx)).continuousAt
    have h2 : ContinuousAt (fun x : ℝ × ℝ => bridgeCentre false + a • cat x.1 x.2) x := by
      have : Continuous fun x : ℝ × ℝ => cat x.1 x.2 := by unfold cat BridgeCurvature.vec; fun_prop
      exact (continuous_const.add (this.const_smul a)).continuousAt
    have h3 := (h1.const_smul r).add h2
    refine h3.congr (Eventually.of_forall fun z => ?_)
    change r • (r⁻¹ • (Y z - _)) + _ = Y z
    rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul, sub_add_cancel]
  have inj (x) (hx : x ∈ D) : crossOf (fderiv ℝ (fun x => Q (Y x)) x) ≠ 0 := by
    have g := (imm α a 0 x₀ D _ Y (fun _ _ => 0) hD hDc (hDb.trans (ball_subset_ball (by norm_num))) ha.le ha1.le hp hx₀ (by linarith) le_rfl b1 (fun _ => ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩) P Q
      (by rw [cen, map_zero, add_zero]; linarith)).2.2.1 x hx
    clear_value Y
    have g' : 0 < gdet (surfaceEntries Y x) := by unfold surfaceEntries; exact g.trans_eq (gdet_entries _ _ _ _)
    rw [gdet_chart] at g'
    have e : fderiv ℝ (fun x => Q (Y x)) x = (Q.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp (fderiv ℝ Y x) := Q.toContinuousLinearEquiv.comp_fderiv
    intro z
    have := cross_isometry Q (fderiv ℝ Y x)
    rw [← e, z, norm_zero] at this
    linarith
  -- the fixed place
  let P' : ExteriorAmbient := EuclideanSpace.single 0 12
  have nP : ‖P'‖ = 12 := by simp only [P']; rw [PiLp.norm_single]; norm_num
  have away (A : ExteriorAmbient) (hA : 12 ≤ ‖A‖) (x) (hx : x ∈ D) : 11 ≤ ‖A + Q (Y x)‖ := by
    have h1 := norm_sub_norm_le A (-Q (Y x))
    rw [sub_neg_eq_add, norm_neg, LinearIsometryEquiv.norm_map] at h1
    linarith [near x hx]
  have R := main a b c k s η S B' v hp hat hbc mid mQ nQ hS hcut F tail x₀ D hx₀ hD hDc hDb hDR P' Q (by rw [cen, map_zero, add_zero, nP])
    (fun x hx => (by norm_num : (1 : ℝ) ≤ 11).trans (away P' nP.ge x hx)) w w' m m' e hw hw' hm0 hm0' he0 (hmρ.trans (mul_le_mul_of_nonneg_right r1 r0.le)) (hmρ'.trans (mul_le_mul_of_nonneg_right r1 r0.le)) jw jw' jd
  have shift (w : ℝ × ℝ → ℝ) (m : ℝ) (hm : m ≤ ρ' * r) (jw : VB D (hd α) m (vjet w)) (p) (hp' : p ∈ D) :
      Nonlinear.chartRemainder β (fun x => P + Q (neckPiece false χ ψ S a k b c B I x)) r w p = Nonlinear.chartRemainder β (fun x => P' + Q (Y x)) r w p := by
    have ger : (fun x => P + Q (neckPiece false χ ψ S a k b c B I x)) =ᶠ[𝓝 p] fun x => P + Q (Y x) := by filter_upwards [hD.mem_nhds hp'] with q hq using congrArg (fun z => P + Q z) (eq q hq)
    rw [chartRemainder_congr_chart ger]
    refine chartRemainder_shift (Y := fun x => Q (Y x)) fl hV hη r0 (Q.continuous.continuousAt.comp (cont p hp')) ?_
    filter_upwards [hD.mem_nhds hp'] with q hq
    have w1 : |w q| ≤ ρ' * r := ((norm_le_pi_norm (vjet w q) 0).trans (jw.bound q hq)).trans hm
    have w2 : |r⁻¹ * w q| ≤ ρ' := by
      rw [abs_mul, abs_inv, abs_of_pos r0, inv_mul_le_iff₀ r0]
      linarith
    have w3 : ρ' * r ≤ ρ' := mul_le_of_le_one_right hρ'.le rone
    exact ⟨by linarith [away P hP q hq], by linarith [away P' nP.ge q hq], inj q hq, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  exact R.congr fun p hp' => by rw [shift w m hmρ jw p hp', shift w' m' hmρ' jw' p hp']


end Steklov.Realization.Nonlinear
