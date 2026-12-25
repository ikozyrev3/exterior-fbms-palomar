module

public import SteklovLean.Realization.Finite.BridgeCurvatureLemma
public import SteklovLean.Realization.Finite.ForcedTailRing
public import SteklovLean.Realization.Finite.RingJet

@[expose] public section

/-!
# Curvature of the forced bridges on their tails

Over the whole range `C₀ a ≤ r ≤ 4ρ`, `C₀ = 1/ε`, each tail of a bridge with force profile is the graph
of one function `F`, at scaled distance `C a²` from `B ± (𝔥₀+𝔥₁+β·x)`. On the ring of radius `R` its
normalized curvature is at most `C ((a R²+a²)(1+log (R/a))² + η R²)`, its slope at most one and its second derivative at
most `1/R`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open ScaledHolder BridgeScale BridgeTail
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- `X` lies on the tail over `x`, and its longitudinal parameter is unique. -/
def tailOver (half : Bool) (χ : ℝ → ℝ) (a k b c sign : ℝ) (B : ℝ × ℝ → ℝ) (x : ℂ) (h : ℝ) : Prop :=
  ∃ σ : ℝ, 1 < sign*σ ∧ forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
    (∀ s, 0 ≤ sign*s → forcedRadius half χ a k b c x.arg s = ‖x‖ → s = σ) ∧
    let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg+forceVector χ a b c σ x.arg
    X 0 = x.re ∧ X 1 = x.im ∧ X 2 = h

theorem tailOver_unique {half : Bool} {χ : ℝ → ℝ} {a k b c sign : ℝ} {B : ℝ × ℝ → ℝ} {x : ℂ}
    {h h' : ℝ} (H : tailOver half χ a k b c sign B x h) (H' : tailOver half χ a k b c sign B x h') :
    h = h' := by
  obtain ⟨σ,s₁,s₂,_,_,_,s₃⟩ := H
  obtain ⟨σ',_,_,t₂,_,_,t₃⟩ := H'
  obtain rfl := t₂ σ (by linarith) s₂
  exact s₃.symm.trans t₃

/-- **The tails of the forced bridges.** -/
theorem forced_tails {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) (half : Bool)
    {α K r₀ U : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 1 ≤ U) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧ 0 < C ∧ ∀ (B : ℝ × ℝ → ℝ) (k t η : ℝ), MiddleGraph half α K r₀ k t η B →
      ∀ a b c ρ sign : ℝ, 0 < a → |sign| = 1 → a/ε ≤ ρ → ρ ≤ ε → |b|+|c| ≤ U*a →
      ∃ F : ℂ → ℝ,
        (∀ x : ℂ, a/ε ≤ ‖x‖ → ‖x‖ ≤ 4*ρ → (half = true → 0 ≤ x.re) →
          tailOver half χ a k b c sign B x (F x)) ∧
        ∀ R, a/ε ≤ R → R ≤ ρ →
          (MemScaledHolder (matchingRing half R) 4 α R
              (fun x => F x-forcedTail half a b c sign B x) ∧
            scaledHolderNorm (matchingRing half R) 4 α R
              (fun x => F x-forcedTail half a b c sign B x) ≤ C*a^2) ∧
          ringJet half R F ∧
          RingBound half α R (C*((a*R^2+a^2)*(1+Real.log (R/a))^2+η*R^2))
            (fun x => R^2*graphCurv half F x) := by
  classical
  let V := max U K
  have hV : 1 ≤ V := hU.trans (le_max_left _ _)
  have hM : 0 < 8*K := by positivity
  obtain ⟨ε₁,C₁,hε₁,hC₁,tail⟩ := forced_tail_at hc he hs hn hm hM hV half ha ha1
  obtain ⟨ε₂,C₂,hε₂,hC₂,near⟩ := near_tail_curvature hM hV half ha ha1
  obtain ⟨ε₃,hε₃,slope⟩ := tail_jet hM hV half ha ha1
  let ε := min (min ε₁ (min ε₂ ε₃)) (min (min (1/16) (r₀/16)) (1/(C₁+1)))
  have hε : 0 < ε := by unfold ε; positivity
  have e₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₆ : ε ≤ ε₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e₃ : ε ≤ 1/16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e₄ : ε ≤ r₀/16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e₅ : ε*(C₁+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,C₁+C₂*(1+C₁),hε,by linarith,by positivity,?_⟩
  intro B k t η mid a b c ρ sign hp hsg haρ hρ hbc
  have hη : 0 ≤ η := (abs_nonneg _).trans mid.center
  have hbc' : |b|+|c| ≤ V*a := hbc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  have hk : |k| ≤ V := (mid.coeff hr₀).1.trans (le_max_right _ _)
  have ball (r : ℝ) (h : 0 < r) (h' : r ≤ ρ) := mid.ball_norm (R := 16*r) (by positivity)
    (by linarith) (by linarith)
  have aε : a ≤ ε := by
    have h := (div_le_iff₀ hε).mp (haρ.trans hρ)
    exact h.trans (mul_le_of_le_one_left hε.le (by linarith))
  let F : ℂ → ℝ := fun x => if h : ∃ y, tailOver half χ a k b c sign B x y then h.choose else 0
  have eF {x : ℂ} {y : ℝ} (h : tailOver half χ a k b c sign B x y) : F x = y := by
    have h' : ∃ y, tailOver half χ a k b c sign B x y := ⟨y,h⟩
    simp only [F,dite_eq_ite,dif_pos h']
    exact tailOver_unique h'.choose_spec h
  have ring (R : ℝ) (h₁ : a/ε ≤ R) (h₂ : R ≤ ρ) : 0 < R ∧ ∃ E : ℂ → ℝ,
      MemScaledHolder (matchingRing half R) 4 α R E ∧
      scaledHolderNorm (matchingRing half R) 4 α R E ≤ C₁*a^2 ∧
      ContDiffOn ℝ ∞ (fun x => forcedTail half a b c sign B x+E x) (ringP half R) ∧
      ∀ x ∈ matchingRing half R,
        tailOver half χ a k b c sign B x (forcedTail half a b c sign B x+E x) := by
    have hR : 0 < R := (div_pos hp hε).trans_le h₁
    obtain ⟨mB,nB⟩ := ball R hR h₂
    refine ⟨hR,tail R a k b c sign hR (by linarith) hp ?_ hk hbc' hsg B
      (mid.smooth.mono (Metric.ball_subset_ball (by linarith))) mB nB⟩
    have h := (div_le_iff₀ hε).mp h₁
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right e₁ hR.le)
  refine ⟨F,fun x h₁ h₂ h₃ => ?_,fun R h₁ h₂ => ?_⟩
  · obtain ⟨hR,E,_,_,_,g⟩ := ring (min ‖x‖ ρ) (le_min h₁ haρ) (min_le_right _ _)
    have hx : x ∈ matchingRing half (min ‖x‖ ρ) := by
      have a₁ : min ‖x‖ ρ ≤ ‖x‖ := min_le_left _ _
      have a₂ : ‖x‖ ≤ 4*min ‖x‖ ρ := by
        rcases min_cases ‖x‖ ρ with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith [norm_nonneg x]
      cases half
      · exact ⟨a₁,a₂⟩
      · exact ⟨⟨a₁,a₂⟩,h₃ rfl⟩
    rw [eF (g x hx)]
    exact g x hx
  obtain ⟨hR,E,mE,nE,sE,g⟩ := ring R h₁ h₂
  have eq : EqOn (fun x => F x-forcedTail half a b c sign B x) E (matchingRing half R) := by
    intro x hx
    dsimp only
    rw [eF (g x hx)]; ring
  have sub : ringP half R ⊆ matchingRing half R := by
    intro x hx
    cases half
    · exact ⟨hx.1.le,hx.2.1.le⟩
    · exact ⟨⟨hx.1.le,hx.2.1.le⟩,(hx.2.2 rfl).le⟩
  have mF : MemScaledHolder (matchingRing half R) 4 α R
      (fun x => F x-forcedTail half a b c sign B x) := mE.congr eq.symm
  have nF : scaledHolderNorm (matchingRing half R) 4 α R
      (fun x => F x-forcedTail half a b c sign B x) ≤ C₁*a^2 := by
    unfold scaledHolderNorm at nE ⊢
    rwa [eScaledHolderNorm_congr _ _ _ _ eq]
  have sF : ContDiffOn ℝ ∞ F (ringP half R) := sE.congr fun x hx => eF (g x (sub hx))
  have a2 : 0 ≤ a^2 := sq_nonneg a
  have mono (s : ℝ) (h : a/ε ≤ s) : a/ε₂ ≤ s := (div_le_div_of_nonneg_left hp.le hε e₂).trans h
  have small : C₁*a^2 ≤ a := by
    have : C₁*a ≤ 1 := by
      have := mul_le_mul_of_nonneg_left aε hC₁.le
      linarith
    calc C₁*a^2 = C₁*a*a := by ring
      _ ≤ 1*a := mul_le_mul_of_nonneg_right this hp.le
      _ = a := one_mul a
  refine ⟨⟨mF,nF.trans (mul_le_mul_of_nonneg_right (by
    have : 0 ≤ C₂*(1+C₁) := by positivity
    linarith) a2)⟩,?_,?_⟩
  · obtain ⟨mB,nB⟩ := ball R hR h₂
    exact slope a R sign b c (C₁*a^2) hp hsg ((div_le_div_of_nonneg_left hp.le hε e₆).trans h₁)
      ((h₂.trans hρ).trans e₆) hbc' B mid.value mB nB F small sF mF nF
  have res := near a ρ sign b c hp hsg (mono ρ haρ) (hρ.trans e₂) hbc' B mid.value
    (mid.smooth.mono (Metric.ball_subset_ball (by linarith))) ball R (C₁*a^2) (η*R^2) F (mono R h₁) h₂
    (by positivity) small sF mF nF (mid.defect R hR (by linarith))
  refine res.weaken hR ?_
  have aR : 1 ≤ R/a := by
    rw [one_le_div hp]
    exact ((div_le_iff₀ hε).mp h₁).trans (mul_le_of_le_one_right hR.le (by linarith))
  have lg := Real.log_nonneg aR
  let Q := (1+Real.log (R/a))^2
  have hQ : 1 ≤ Q := one_le_pow₀ (by linarith)
  have q₁ : a^2 ≤ (a*R^2+a^2)*Q :=
    (by linarith [show 0 ≤ a*R^2 by positivity] : a^2 ≤ a*R^2+a^2).trans
      (le_mul_of_one_le_right (by positivity) hQ)
  have q₂ : 0 ≤ (a*R^2+a^2)*Q := by positivity
  have q₃ : 0 ≤ η*R^2 := by positivity
  change C₂*((a*R^2+a^2)*Q+C₁*a^2+η*R^2) ≤ (C₁+C₂*(1+C₁))*((a*R^2+a^2)*Q+η*R^2)
  have q₄ := mul_le_mul_of_nonneg_left q₁ hC₁.le
  have q₅ : (a*R^2+a^2)*Q+C₁*a^2+η*R^2 ≤ (1+C₁)*((a*R^2+a^2)*Q+η*R^2) := by
    linarith [mul_nonneg hC₁.le q₃]
  have q₆ := mul_le_mul_of_nonneg_left q₅ hC₂
  have q₇ : 0 ≤ C₁*((a*R^2+a^2)*Q+η*R^2) := by positivity
  linarith

end SteklovLean.Realization.Finite.InitialError
