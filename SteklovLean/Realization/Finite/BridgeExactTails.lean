module

public import SteklovLean.Realization.Finite.ArticleUnforcedPolygon
public import SteklovLean.Realization.Finite.BridgeForceGraph
public import SteklovLean.Realization.Finite.BridgeForceSmall

@[expose] public section

/-!
# Exact tails of the bridges

Item (2) of the bridge curvature lemma. The unforced bridge is the case of zero force
coefficients of the force expansion on a scaled ring; the rings with `C₀ a ≤ R ≤ ρ` cover the
whole range `C₀ a ≤ r ≤ 4ρ`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1000000

theorem forceHeight_zero (χ : ℝ → ℝ) (a σ φ : ℝ) : forceHeight χ a 0 0 σ φ = 0 := by
  simp [forceHeight,forceAngle]

/-- Item (2) of the bridge curvature lemma on one ring. -/
theorem exact_tail_ring {α M U : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (half : Bool)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ a k R sign : ℝ, 0 < a → 0 < R → |sign| = 1 →
      a ≤ ε → a/R ≤ ε → R ≤ 1 → |k| ≤ U →
      ∀ B : ℝ × ℝ → ℝ, MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B →
      scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2 →
      ∃ w : ℂ → ℝ, MemScaledHolder (matchingRing half R) 4 α R w ∧
        scaledHolderNorm (matchingRing half R) 4 α R w ≤ L*a^2 ∧
        ∀ x ∈ matchingRing half R, ∃ σ : ℝ, 1 < sign*σ ∧
          rawRadius half a k σ x.arg = ‖x‖ ∧
          (∀ t, 0 ≤ sign*t → rawRadius half a k t x.arg = ‖x‖ → t = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧
          X 2 = B (x.re,x.im) + sign*(a*Real.arcosh (‖x‖/a) + sphericalTail half a x) + w x := by
  obtain ⟨χ,hc,he,hs,hn,hm⟩ := exists_force_cutoff
  obtain ⟨J,K,δ,L,hδ,hL,h⟩ := force_graph hM hc he hs hn hm half ha ha1
  obtain ⟨ε,hε,hsmall⟩ := force_parameters_small J K hδ hU
  refine ⟨min ε 1,L*(1+3*U),by positivity,by positivity,?_⟩
  intro a k R sign hp hr hsg ha' hq hR hk B hB hN
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hsmall a k 0 0 R sign hp hr hsg (ha'.trans (min_le_left _ _))
    (hq.trans (min_le_left _ _)) hk (by simp; positivity)
  obtain ⟨w,mw,nw,xw⟩ := h a k 0 0 R sign hp hr hsg h₁ h₂ h₃ h₄ B hB hN
  refine ⟨w,mw,nw.trans ?_,?_⟩
  · have q1 : a/R ≤ 1 := hq.trans (min_le_right _ _)
    have q2 : a^2/R ≤ a := by
      rw [sq,mul_div_assoc]; exact mul_le_of_le_one_right hp.le q1
    have i₁ := mul_le_mul (mul_le_of_le_one_right hp.le hR) h₆ (norm_nonneg _) hp.le
    have i₂ := mul_le_mul q2 h₆ (norm_nonneg _) hp.le
    have i₃ := mul_le_mul_of_nonneg_left hk (sq_nonneg a)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    unfold forceGraphSize
    simp only [Prod.mk_zero_zero,norm_zero,mul_zero,zero_mul,add_zero]
    nlinarith
  · intro x hx
    obtain ⟨σ,s₁,s₂,s₃,s₄⟩ := xw x hx
    have e (t : ℝ) : forcedRadius half χ a k 0 0 x.arg t = rawRadius half a k t x.arg := by
      simp [forcedRadius,forceHeight_zero]
    simp only [e] at s₂ s₃
    refine ⟨σ,s₁,s₂,s₃,?_⟩
    simpa [forceVector,forceHeight_zero] using s₄

/-- Item (2) of the bridge curvature lemma: over the whole range `C₀ a ≤ r ≤ 4ρ`, with
`C₀ = 1/ε`, each tail is the graph of `B ± (𝔥₀+𝔥₁) + w`, with one function `w` whose scaled
norm on every ring is at most `L a²`. -/
theorem exact_tails {α M U : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (half : Bool)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ a k ρ sign : ℝ, 0 < a → |sign| = 1 →
      a ≤ ε → a/ε ≤ ρ → ρ ≤ 1 → |k| ≤ U →
      ∀ B : ℝ × ℝ → ℝ, (∀ R, 0 < R → R ≤ ρ →
        MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B ∧
        scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2) →
      ∃ w : ℂ → ℝ, (∀ R, a/ε ≤ R → R ≤ ρ → MemScaledHolder (matchingRing half R) 4 α R w ∧
        scaledHolderNorm (matchingRing half R) 4 α R w ≤ L*a^2) ∧
        ∀ x : ℂ, a/ε ≤ ‖x‖ → ‖x‖ ≤ 4*ρ → (half = true → 0 ≤ x.re) → ∃ σ : ℝ, 1 < sign*σ ∧
          rawRadius half a k σ x.arg = ‖x‖ ∧
          (∀ t, 0 ≤ sign*t → rawRadius half a k t x.arg = ‖x‖ → t = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧
          X 2 = B (x.re,x.im) + sign*(a*Real.arcosh (‖x‖/a) + sphericalTail half a x) + w x := by
  classical
  obtain ⟨ε,L,hε,hL,h⟩ := exact_tail_ring hM hU half ha ha1
  refine ⟨ε,L,hε,hL,?_⟩
  intro a k ρ sign hp hsg ha' hρ hρ1 hk B hB
  let P (x : ℂ) (σ : ℝ) := 0 ≤ sign*σ ∧ rawRadius half a k σ x.arg = ‖x‖
  let w : ℂ → ℝ := fun x => if hx : ∃ σ, P x σ then
    rawPoint half a k (fun u v => B (u,v)) hx.choose x.arg 2 -
      (B (x.re,x.im) + sign*(a*Real.arcosh (‖x‖/a) + sphericalTail half a x)) else 0
  have ring (R : ℝ) (h₁ : a/ε ≤ R) (h₂ : R ≤ ρ) :
      (MemScaledHolder (matchingRing half R) 4 α R w ∧
        scaledHolderNorm (matchingRing half R) 4 α R w ≤ L*a^2) ∧
      ∀ x ∈ matchingRing half R, ∃ σ : ℝ, 1 < sign*σ ∧
          rawRadius half a k σ x.arg = ‖x‖ ∧
          (∀ t, 0 ≤ sign*t → rawRadius half a k t x.arg = ‖x‖ → t = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧
          X 2 = B (x.re,x.im) + sign*(a*Real.arcosh (‖x‖/a) + sphericalTail half a x) + w x := by
    have hR : 0 < R := (div_pos hp hε).trans_le h₁
    have hq : a/R ≤ ε := (div_le_iff₀ hR).mpr (by have := (div_le_iff₀ hε).mp h₁; linarith)
    obtain ⟨mB,nB⟩ := hB R hR h₂
    obtain ⟨v,mv,nv,xv⟩ := h a k R sign hp hR hsg ha' hq (h₂.trans hρ1) hk B mB nB
    have e : EqOn v w (matchingRing half R) := by
      intro x hx
      obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := xv x hx
      have hx' : ∃ σ, P x σ := ⟨σ,by linarith,s₂⟩
      have hσ : hx'.choose = σ := s₃ _ hx'.choose_spec.1 hx'.choose_spec.2
      simp only [w,dif_pos hx',hσ,s₄]
      ring
    refine ⟨⟨mv.congr e,?_⟩,fun x hx => ?_⟩
    · unfold scaledHolderNorm at nv ⊢
      rwa [← eScaledHolderNorm_congr _ 4 α R e]
    · have := xv x hx
      rwa [e hx] at this
  refine ⟨w,fun R h₁ h₂ => (ring R h₁ h₂).1,fun x h₁ h₂ h₃ => ?_⟩
  refine (ring (max (a/ε) (‖x‖/4)) (le_max_left _ _) (max_le hρ (by linarith))).2 x ?_
  have hx : max (a/ε) (‖x‖/4) ≤ ‖x‖ ∧ ‖x‖ ≤ 4*max (a/ε) (‖x‖/4) :=
    ⟨max_le h₁ (by linarith [norm_nonneg x]),by linarith [le_max_right (a/ε) (‖x‖/4)]⟩
  cases half
  · exact hx
  · exact ⟨hx,h₃ rfl⟩

end SteklovLean.Realization.Finite.BridgeScale
