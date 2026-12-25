module

public import SteklovLean.Realization.Nonlinear.NeckCutEstimate

@[expose] public section

/-! **The quadratic estimate on the open part of a neck**, for lem:nonlinear: the middle part (`forced_neck_remainder`) and the part near the cut (`neck_cut_remainder`) in one statement. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-- For small `t` the cut is far from the waist. -/
theorem cut_far {t a K S : ℝ} (ht : 0 < t) (hK : 1 ≤ K) (hat : a ≤ K * t) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * Real.sqrt t) (small : Real.sqrt t * (40 * K) < 1) :
    100 ≤ Real.cosh S ∧ 4 < S := by
  have R2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have cS : 100 ≤ Real.cosh S := by
    have e : Real.sqrt t * (K * Real.sqrt t) * Real.cosh S ≥ 5 / 2 * Real.sqrt t := by
      have := mul_le_mul_of_nonneg_right hat (Real.cosh_pos S).le
      rw [hcut] at this
      nlinarith
    have e' : K * Real.sqrt t * Real.cosh S ≥ 5 / 2 := by
      by_contra q
      have := mul_lt_mul_of_pos_left (not_le.mp q) hR
      linarith
    have := Real.cosh_pos S
    nlinarith
  exact ⟨cS, (end_range hS cS 0).1⟩

/-- **The quadratic estimate on the open part of a neck**, up to and slightly beyond the cut: on every open convex part `D` of a patch of radius `1/32` over `|σ| < S + 1/8` the remainder of the actual neck
`neckPiece` satisfies `|R(w) - R(w')| ≤ (C/r) (|w| + |w'|) |w - w'|`, `r = a cosh σ₀`, for `|w|, |w'| ≤ ρ r`. The constants do not depend on `t`, on the neck, the patch and the placement. At a half
centre `D` lies in the open half neck. -/
theorem neck_remainder {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ R₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (hR₀ : 0 ≤ R₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) {η₀ : ℝ} {V : Set (ExteriorAmbient × ExteriorAmbient)}
    {β : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (articleSectionTwoAuxiliaryAmbientOmega x)⁻¹ • n) ∈ V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c k s η S : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a →
      MiddleGraph half α K r₀ k s η B →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t → ∀ F : ℝ → ℂ → ℝ, NeckTails half χ (Real.sqrt t) a k b c B F →
        let X := fun sign => physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) (F sign) (fun x => pull B x + sign * v x)
        ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → Convex ℝ D → D ⊆ ball x₀ (1 / 32) →
          (∀ x ∈ D, |x.1| < S + 1 / 8 ∧ (half = true → |x.2| < Real.pi / 2)) →
          ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), ‖P + Q (bridgeCentre half)‖ ≤ R₀ →
          let r := a * Real.cosh x₀.1
          let Y := fun x => P + Q (neckPiece half χ ψ S a k b c B X x)
          (∀ x ∈ D, 1 ≤ ‖Y x‖) → ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
            m ≤ ρ * r → m' ≤ ρ * r → VB D (hd α) m (vjet w) → VB D (hd α) m' (vjet w') → VB D (hd α) e (fun p => vjet w p - vjet w' p) →
            HB D (hd α) (C / r * ((m + m') * e)) fun p => Nonlinear.chartRemainder β Y r w p - Nonlinear.chartRemainder β Y r w' p := by
  have K0 : 0 < K := by linarith
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, cut⟩ := neck_cut_remainder hc he hs hn hm hψ h0 h1 hM hK hr₀ hR₀ half ha ha1 fl hβ hV
  obtain ⟨ε, ρ₂, C₂, hε, hρ₂, hC₂, core⟩ := forced_neck_remainder hc he hs hm half ha ha1 K0 hr₀ K0 hR₀ fl hβ hV
  refine ⟨min ρ₁ ρ₂, max C₁ C₂, lt_min hρ₁ hρ₂, le_max_of_le_left hC₁, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [cut, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < min (ε / 16) (1 / (40 * K)) by positivity))] with t cut ht small
  intro a b c k s η S B v hp hat hbc mid mQ nQ hS hcut F tails X x₀ D hx₀ hD hDc hDb hDR P Q hP r Y ext w w' m m' e hw hw' hm0 hm0' he0 hmρ hmρ' jw jw' jd
  change 0 < t at ht
  obtain ⟨s1, s2⟩ := lt_min_iff.mp small
  rw [lt_div_iff₀ (by positivity)] at s2
  obtain ⟨cS, S4⟩ := cut_far ht hK hat hS hcut s2
  have r0 : 0 < r := mul_pos hp (Real.cosh_pos _)
  have q0 : 0 ≤ (m + m') * e := by positivity
  have low {k : ℝ} (h : k ≤ min ρ₁ ρ₂ * r) : k ≤ ρ₁ * r ∧ k ≤ ρ₂ * r :=
    ⟨h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) r0.le), h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) r0.le)⟩
  have up {c' : ℝ} (h : c' ≤ max C₁ C₂) : c' / r * ((m + m') * e) ≤ max C₁ C₂ / r * ((m + m') * e) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h r0.le) q0
  have nr {y : ℝ × ℝ} (h : y ∈ D) : |y.1 - x₀.1| < 1 / 32 := by rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_left _ _) (hDb h)
  rcases le_or_gt |x₀.1| (S - 17 / 16) with q | q
  · -- the middle part
    have in1 (y) (hy : y ∈ D) : |y.1| ≤ S - 1 := by linarith [abs_sub_abs_le_abs_sub y.1 x₀.1, nr hy]
    have eq (y) (hy : y ∈ D) : Y y = P + Q (forcedBridge half χ a k b c B y) := by simp only [Y, neckPiece, ite_eq_left (in1 y hy)]
    have rε : r ≤ ε := by
      have h2 : Real.cosh x₀.1 ≤ Real.cosh S := Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 hp.le
      have := Real.sqrt_nonneg t
      rw [hcut] at h3
      change a * Real.cosh x₀.1 ≤ _
      linarith
    have := core B k s η a b c mid hp hbc x₀ hx₀ rε P Q hP D hD hDc (hDb.trans (ball_subset_ball (by norm_num))) (fun y hy => (ext y hy).trans_eq (congrArg norm (eq y hy))) w w' m m' e hw hw' hm0 hm0' he0
      (low hmρ).2 (low hmρ').2 jw jw' jd
    refine (this.congr fun p hp' => ?_).mono (hd_nonneg α) (up (le_max_right _ _))
    have ger : Y =ᶠ[𝓝 p] fun q => P + Q (forcedBridge half χ a k b c B q) := by filter_upwards [hD.mem_nhds hp'] with q hq using eq q hq
    rw [chartRemainder_congr_chart ger, chartRemainder_congr_chart ger]
  · -- the collar of the cut
    have x0 : x₀.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; linarith
    obtain ⟨sign, hsg, sx⟩ : ∃ sign : ℝ, |sign| = 1 ∧ sign * x₀.1 = |x₀.1| := by
      rcases lt_or_gt_of_ne x0 with h | h
      · exact ⟨-1, by norm_num, by rw [abs_of_neg h]; ring⟩
      · exact ⟨1, by norm_num, by rw [abs_of_pos h]; ring⟩
    have := cut a b c k s η S B v hp hat hbc mid mQ nQ hS hcut F tails sign x₀ D hsg hx₀ hD hDc (hDb.trans (ball_subset_ball (by norm_num))) (fun y hy => by
      have h1 : |sign * (y.1 - x₀.1)| < 1 / 32 := by rw [abs_mul, hsg, one_mul]; exact nr hy
      have h2 := abs_lt.mp h1
      have h3 : sign * y.1 ≤ |y.1| := (le_abs_self _).trans_eq (by rw [abs_mul, hsg, one_mul])
      rw [mul_sub, sx] at h2
      exact ⟨by linarith [h2.1], by linarith [(hDR y hy).1], (hDR y hy).2⟩) P Q hP ext w w' m m' e hw hw' hm0 hm0' he0 (low hmρ).1 (low hmρ').1 jw jw' jd
    exact this.mono (hd_nonneg α) (up (le_max_left _ _))


end Steklov.Realization.Nonlinear
