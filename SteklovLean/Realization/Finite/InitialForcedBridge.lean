module

public import SteklovLean.Realization.Finite.CoreChart
public import SteklovLean.Realization.Finite.InitialForcedCore
public import SteklovLean.Realization.Finite.InitialForcedTail
public import SteklovLean.Realization.Finite.InitialHalfDone

@[expose] public section

/-!
# The initial error on the bridges

For waists `a ≍ τ`, gradients `|β| ≤ K a` and middle graphs with defect `K (τ|log τ|)²`, the normalized
curvature of a bridge with its force profile is at most `C τ²|log τ|²` from the waist up to the radius
`4√τ`: on unit patches of the parameters for `|σ| ≤ S`, and as a graph over the rings of radius
`a/ε ≤ R ≤ √τ` on the rest.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open ScaledHolder BridgeScale BridgeTail BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The horizontal radius of the forced bridge is at least `a (cosh σ - 1)`. -/
theorem forced_radius_lower {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) (half : Bool)
    {a k b c : ℝ} (ha : 0 < a) (hk : a*(10+|k|/4) ≤ 1/2) (hb : |b|+|c| ≤ 1/4) (σ φ : ℝ)
    (hφ : half = true → |φ| ≤ Real.pi/2) :
    a*(Real.cosh σ-1) ≤ forcedRadius half χ a k b c φ σ := by
  have h₁ := (abs_le.mp (raw_radius_error half a k σ φ hφ)).1
  have h₂ := (abs_le.mp (force_radial_shift hc he hs hn hm ha b c σ φ)).2
  have h₃ : a^2*(10+|k|/4) ≤ a*(1/2) := by
    rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left hk ha.le
  have h₄ : 2*a*(|b|+|c|) ≤ 2*a*(1/4) := mul_le_mul_of_nonneg_left hb (by positivity)
  unfold forcedRadius
  linarith

/-- The size of the tail estimate at radii up to `√τ`. -/
theorem tail_number {K τ a R : ℝ} (hK : 1 ≤ K) (ht : 0 < τ) (ha : 0 < a) (hta : τ ≤ K*a)
    (hat : a ≤ K*τ) (hl : 1 ≤ |Real.log τ|) (h1 : τ ≤ 1) (haR : a ≤ R) (hR : R ≤ Real.sqrt τ) :
    (a*R^2+a^2)*(1+Real.log (R/a))^2+K*(τ*|Real.log τ|)^2*R^2 ≤
      ((K+K^2)*(2+Real.log K)^2+K)*(τ^2*|Real.log τ|^2) := by
  have K0 : 0 < K := by linarith
  have R0 : 0 < R := ha.trans_le haR
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have R2 : R^2 ≤ τ := by
    have := pow_le_pow_left₀ R0.le hR 2
    rwa [Real.sq_sqrt ht.le] at this
  let l := |Real.log τ|
  have el : l = -Real.log τ := abs_of_nonpos (Real.log_nonpos ht.le h1)
  have lK := Real.log_nonneg hK
  have lam0 : 0 ≤ 1+Real.log (R/a) := by
    linarith [Real.log_nonneg ((one_le_div ha).mpr haR)]
  have lam1 : 1+Real.log (R/a) ≤ (2+Real.log K)*l := by
    have h₇ : Real.log (R/a) ≤ Real.log (K/Real.sqrt τ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ ha s0]
      calc R*Real.sqrt τ ≤ Real.sqrt τ*Real.sqrt τ := mul_le_mul_of_nonneg_right hR s0.le
        _ = τ := Real.mul_self_sqrt ht.le
        _ ≤ K*a := hta
    have h₈ : Real.log (K/Real.sqrt τ) = Real.log K+l/2 := by
      rw [Real.log_div K0.ne' s0.ne',Real.log_sqrt ht.le,el]; ring
    have h₉ : Real.log K*1 ≤ Real.log K*l := mul_le_mul_of_nonneg_left hl lK
    have h₁₀ : 1 ≤ l := hl
    linarith
  have h₁ : a*R^2+a^2 ≤ (K+K^2)*τ^2 := by
    have i₁ : a*R^2 ≤ K*τ*τ := mul_le_mul hat R2 (by positivity) (by positivity)
    have i₂ : a^2 ≤ (K*τ)^2 := pow_le_pow_left₀ ha.le hat 2
    linarith
  have h₂ : (1+Real.log (R/a))^2 ≤ ((2+Real.log K)*l)^2 := pow_le_pow_left₀ lam0 lam1 2
  have h₃ := mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
  have h₄ : K*(τ*l)^2*R^2 ≤ K*(τ*l)^2 := mul_le_of_le_one_right (by positivity) (R2.trans h1)
  change _*_+K*(τ*l)^2*R^2 ≤ _*(τ^2*l^2)
  linarith

/-- **The initial error on the bridges.** The constants depend only on the bounds of the middle graph
and of the data, on `χ` and `α`. The last item says that every point of the bridge with `|σ| > S` is
over the range of radii covered by the tails. -/
theorem forced_bridge_curvature {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) (half : Bool)
    {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 1 ≤ K) (hr₀ : 0 < r₀) :
    ∃ S ε C : ℝ, 0 < S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c k t : ℝ) (B : ℝ × ℝ → ℝ),
      0 < a → τ ≤ K*a → a ≤ K*τ → |b|+|c| ≤ K*a →
      MiddleGraph half α K r₀ k t (K*(τ*|Real.log τ|)^2) B →
      let Y := forcedBridge half χ a k b c B
      let D := C*(τ^2*|Real.log τ|^2)
      (∀ x₀ : ℝ × ℝ, |x₀.1| ≤ S → |x₀.2| ≤ 4 →
        let r := a*Real.cosh x₀.1
        nearCatenoid Y a x₀ ∧
        (∀ x ∈ ball x₀ 1, 0 < patchGram Y x ∧ |r^2*meanTrace Y x| ≤ D) ∧
        ∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
          |r^2*meanTrace Y x-r^2*meanTrace Y y| ≤ D*dist x y^α) ∧
      (∀ sign : ℝ, |sign| = 1 → ∃ F : ℂ → ℝ,
        (∀ x : ℂ, a/ε ≤ ‖x‖ → ‖x‖ ≤ 4*Real.sqrt τ → (half = true → 0 ≤ x.re) →
          tailOver half χ a k b c sign B x (F x)) ∧
        ∀ R, a/ε ≤ R → R ≤ Real.sqrt τ → ringJet half R F ∧
          RingBound half α R D (fun x => R^2*graphCurv half F x)) ∧
      ∀ σ φ : ℝ, (half = true → |φ| ≤ Real.pi/2) → S < |σ| →
        2*(a/ε) ≤ forcedRadius half χ a k b c φ σ := by
  have K0 : 0 < K := by linarith
  obtain ⟨ε,C₁,hε,ε1,hC₁,tails⟩ := forced_tails hc he hs hn hm half ha ha1 K0 hr₀ hK
  let S := 2/ε+1
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨ε₂,C₂,hε₂,hC₂,core⟩ := forced_core hc half (S := S) ha ha1 K0 hr₀ K0
  let Z := (K+K^2)*(2+Real.log K)^2+K
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨S,ε,C₂*K^2+C₁*Z,hS,⟨hε,ε1⟩,by positivity,?_⟩
  let κ := min (min ε (ε/K)) (min (min (min 1 (1/(16*(K*(C₂*Real.cosh S))))) (ε₂/K)) (1/(K*(20+4*K))))
  have hκ : 0 < κ := by unfold κ; positivity
  filter_upwards [root_log_small hκ,self_mem_nhdsWithin] with τ ⟨sκ,_,hl⟩ ht
  change 0 < τ at ht
  simp only [κ,le_min_iff] at sκ
  obtain ⟨⟨s₁,s₂⟩,⟨⟨s₃,s₆⟩,s₄⟩,s₅⟩ := sκ
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ss := Real.mul_self_sqrt ht.le
  have τs : τ ≤ Real.sqrt τ := by
    calc τ = Real.sqrt τ*Real.sqrt τ := ss.symm
      _ ≤ 1*Real.sqrt τ := mul_le_mul_of_nonneg_right s₃ s0.le
      _ = _ := one_mul _
  intro a b c k t B hp hta hat hbc mid Y D
  have a₁ : a/ε ≤ Real.sqrt τ := by
    rw [div_le_iff₀ hε]
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ K0).mp s₂) s0.le
    calc a ≤ K*(Real.sqrt τ*Real.sqrt τ) := by rwa [ss]
      _ = Real.sqrt τ*K*Real.sqrt τ := by ring
      _ ≤ ε*Real.sqrt τ := h
      _ = _ := mul_comm _ _
  have a₂ : a ≤ ε₂ := by
    have h := (le_div_iff₀ K0).mp s₄
    have := mul_le_mul_of_nonneg_left τs K0.le
    linarith
  have a₃ : a*(20+4*K) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < K*(20+4*K))).mp s₅
    calc a*(20+4*K) ≤ K*Real.sqrt τ*(20+4*K) := mul_le_mul_of_nonneg_right
          (hat.trans (mul_le_mul_of_nonneg_left τs K0.le)) (by positivity)
      _ = Real.sqrt τ*(K*(20+4*K)) := by ring
      _ ≤ 1 := h
  have t0 : 0 ≤ τ^2*|Real.log τ|^2 := by positivity
  have D₁ : C₂*a^2 ≤ D := by
    have h₁ : a^2 ≤ (K*τ)^2 := pow_le_pow_left₀ hp.le hat 2
    have h₂ : τ^2 ≤ τ^2*|Real.log τ|^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans_eq (mul_pow K τ 2)) hC₂.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C₂*K^2)
    have h₅ : 0 ≤ C₁*Z*(τ^2*|Real.log τ|^2) := by positivity
    simp only [D]
    linarith
  refine ⟨fun x₀ h₁ h₂ => ?_,fun sign hsg => ?_,fun σ φ hφ hσ => ?_⟩
  · obtain ⟨⟨g₃,g₄⟩,g₁,g₂⟩ := core B k t _ a b c mid hp a₂ hbc x₀ h₁ h₂
    have chS : Real.cosh x₀.1 ≤ Real.cosh S := by
      rw [Real.cosh_le_cosh]
      exact h₁.trans (le_abs_self S)
    refine ⟨nearCatenoid_of_holder (mul_pos hp (Real.cosh_pos _)) (by positivity) ?_ g₃ g₄,?_⟩
    · have h₃ := (le_div_iff₀ (by positivity : 0 < 16*(K*(C₂*Real.cosh S)))).mp s₆
      have h₄ := mul_le_mul_of_nonneg_right (hat.trans (mul_le_mul_of_nonneg_left τs K0.le))
        (by positivity : 0 ≤ C₂*Real.cosh S)
      have h₅ : a*(C₂*Real.cosh S) ≤ 1/16 := by linarith
      calc a*Real.cosh x₀.1*(C₂*a) ≤ a*Real.cosh S*(C₂*a) := by gcongr
        _ = a*(a*(C₂*Real.cosh S)) := by ring
        _ ≤ a*(1/16) := mul_le_mul_of_nonneg_left h₅ hp.le
        _ = _ := by ring
    exact ⟨fun x hx => ⟨(g₁ x hx).1,(g₁ x hx).2.trans D₁⟩,fun x hx y hy =>
      (g₂ x hx y hy).trans (mul_le_mul_of_nonneg_right D₁ (by positivity))⟩
  · obtain ⟨F,g₁,g₂⟩ := tails B k t _ mid a b c (Real.sqrt τ) sign hp hsg a₁ s₁ hbc
    refine ⟨F,g₁,fun R h₁ h₂ => ⟨(g₂ R h₁ h₂).2.1,(g₂ R h₁ h₂).2.2.weaken
      ((div_pos hp hε).trans_le h₁) ?_⟩⟩
    have aR : a ≤ R := (le_div_self hp.le hε (by linarith)).trans h₁
    have h₃ := mul_le_mul_of_nonneg_left (tail_number hK ht hp hta hat hl (τs.trans s₃) aR h₂) hC₁.le
    have h₅ : 0 ≤ C₂*K^2*(τ^2*|Real.log τ|^2) := by positivity
    simp only [D]
    linarith
  · have hk := (mid.coeff hr₀).1
    have low := forced_radius_lower hc he hs hn hm half (k := k) (b := b) (c := c) hp (by
      have := mul_le_mul_of_nonneg_left hk hp.le
      have : 0 ≤ a*K := by positivity
      linarith) (by linarith [mul_pos hp K0]) σ φ hφ
    refine le_trans ?_ low
    rw [show 2*(a/ε) = a*(2/ε) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have h₁ : |σ| ≤ Real.sinh |σ| := Real.self_le_sinh_iff.mpr (abs_nonneg σ)
    have h₂ := Real.sinh_lt_cosh |σ|
    rw [Real.cosh_abs] at h₂
    change 2/ε+1 < |σ| at hσ
    linarith

end SteklovLean.Realization.Finite.InitialError
