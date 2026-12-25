module

public import SteklovLean.Realization.Finite.BridgeCurvatureLemma
public import SteklovLean.Realization.Finite.ForcedTailRing
public import SteklovLean.Realization.Finite.InnerAnnulus

@[expose] public section

/-!
# The inner matching annulus at small waists

For every middle graph, the forced bridge tail, the plateau graph and their interpolation on
`√t ≤ |x| ≤ 4√t` have normalized curvature at most `C (t² |log t|² + η t)`, uniformly in the
waist, the gradient, the middle graph and the half gap.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

/-- The numerical estimate behind `inner_matching`. -/
theorem num_matching {t a l lam K D N η C₀ : ℝ} (ht : 0 < t) (ha : 0 < a) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (haK : a ≤ K*t) (h0 : 0 ≤ lam) (hlam : lam ≤ N*l) (hD : 0 ≤ D) (hη : 0 ≤ η) (hC : 0 ≤ C₀) :
    C₀*((a*t+a^2)*lam^2+D*(t^2*l^2)+a^3/t+η*t) ≤
      C₀*((K+K^2)*N^2+D+K^3+1)*(t^2*l^2+η*t) := by
  have l2 : 1 ≤ l^2 := one_le_pow₀ hl
  have h₁ : a*t+a^2 ≤ (K+K^2)*t^2 := by
    have := mul_le_mul_of_nonneg_right haK ht.le
    have := pow_le_pow_left₀ ha.le haK 2
    nlinarith
  have h₂ : lam^2 ≤ N^2*l^2 := by
    have := pow_le_pow_left₀ h0 hlam 2
    rwa [mul_pow] at this
  have h₃ : (a*t+a^2)*lam^2 ≤ (K+K^2)*t^2*(N^2*l^2) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₄ : a^3/t ≤ K^3*(t^2*l^2) := by
    have := pow_le_pow_left₀ ha.le haK 3
    have h₅ : K^3*t^2*1 ≤ K^3*t^2*l^2 := mul_le_mul_of_nonneg_left l2 (by positivity)
    have h₆ : a^3/t ≤ K^3*t^2 := by
      rw [div_le_iff₀ ht]
      calc a^3 ≤ (K*t)^3 := this
        _ = K^3*t^2*t := by ring
    linarith
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h₇ : 0 ≤ ((K+K^2)*N^2+D+K^3)*(η*t) := by positivity
  have h₈ : 0 ≤ t^2*l^2 := by positivity
  nlinarith

/-- **The inner matching annulus.** -/
theorem inner_matching {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K r₀ : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 < r₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) (p q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c sign k s η : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ),
      0 < a → t ≤ K*a → a ≤ K*t → |b|+|c| ≤ K*a → |sign| = 1 → MiddleGraph half α K r₀ k s η B →
      ContDiffOn ℝ ∞ v (ringP half (Real.sqrt t)) →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x-(articleCatenoidLogTail a ‖x‖+sphericalTail half a x+(b*x.re+c*x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x-(articleCatenoidLogTail a ‖x‖+sphericalTail half a x+(b*x.re+c*x.im))) ≤
          K*(a*|Real.log t|^2*t) →
      ∃ F : ℂ → ℝ, (∀ x ∈ matchingRing half (Real.sqrt t), ∃ σ : ℝ, 1 < sign*σ ∧
          forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
          (∀ u, 0 ≤ sign*u → forcedRadius half χ a k b c x.arg u = ‖x‖ → u = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg+forceVector χ a b c σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧ X 2 = F x) ∧
        ContDiffOn ℝ ∞ F (ringP half (Real.sqrt t)) ∧
        let G := fun x : ℂ => pull B x+sign*v x
        let S := C*(t^2*|Real.log t|^2+η*t)
        RingBound half α (Real.sqrt t) S (fun x => (Real.sqrt t)^2*graphCurv half F x) ∧
        RingBound half α (Real.sqrt t) S (fun x => (Real.sqrt t)^2*graphCurv half G x) ∧
        RingBound half α (Real.sqrt t) S (fun x => (Real.sqrt t)^2*graphCurv half
          (physicalPregluingBlend (p*Real.sqrt t) (q*Real.sqrt t) F G) x) ∧
        ringJet half (Real.sqrt t) (physicalPregluingBlend (p*Real.sqrt t) (q*Real.sqrt t) F G) := by
  have hM : 0 < 8*K := by linarith
  obtain ⟨ε₁,C₁,hε₁,hC₁,tail⟩ := forced_tail_ring hc he hs hn hm hM hK half ha ha1
  obtain ⟨ε,C₀,hε,hC₀,ann⟩ := inner_annulus hM hK half ha ha1 p q
  let D := C₁+K*K
  have hD : 0 ≤ D := by unfold D; positivity
  let N := 2+Real.log K
  have hN : 2 ≤ N := by unfold N; linarith [Real.log_nonneg hK]
  let Z := (K+K^2)*N^2+D+K^3+1
  have hZ : 0 < Z := by unfold Z; positivity
  have K0 : 0 < K := by linarith
  refine ⟨(C₀+1)*Z,by positivity,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have hlog : Tendsto (fun t => (Real.log t*Real.sqrt t)^2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t => Real.log t*Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [Real.sqrt_eq_rpow]
      exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
    simpa using this.pow 2
  have small (d : ℝ) (hd : 0 < d) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < d :=
    hlim.eventually (gt_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin,small _ hε,small _ (div_pos hε K0),
    small _ (show 0 < min 1 r₀/16 by positivity),
    (eventually_lt_nhds hε₁).filter_mono nhdsWithin_le_nhds,small _ (div_pos one_pos K0),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
    hlog.eventually (gt_mem_nhds (show 0 < ε/((D+K^3)*K+1) by positivity))]
    with t ht h₁ h₂ h₃ h₄ h₇' h₅ h₆
  intro a b c sign k s η B v hp hta hat hbc hsg mid sv mQ nQ
  change 0 < t at ht
  let R := Real.sqrt t
  change R < ε at h₁
  change R < ε/K at h₂
  change R < min 1 r₀/16 at h₃
  change R < 1/K at h₇'
  change (Real.log t*R)^2 < _ at h₆
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  have R2 : R^2 = t := Real.sq_sqrt ht.le
  let l := |Real.log t|
  have el : l = -Real.log t := abs_of_nonpos (by linarith)
  have hl : 1 ≤ l := by rw [el]; linarith
  have l2 : 1 ≤ l^2 := one_le_pow₀ hl
  have hη : 0 ≤ η := (abs_nonneg _).trans mid.center
  have b1 : 16*R ≤ 1 := by linarith [min_le_left 1 r₀]
  have b2 : 16*R ≤ r₀ := by linarith [min_le_right 1 r₀]
  have ball (r : ℝ) (h : 0 < r) (h' : r ≤ R) := mid.ball_norm (R := 16*r) (by positivity)
    (by linarith) (by linarith)
  have sB : ContDiffOn ℝ ∞ B (Metric.ball 0 (16*R)) :=
    mid.smooth.mono (Metric.ball_subset_ball b2)
  obtain ⟨E,mE,nE,sF,g⟩ := tail t a k b c sign ht h₄.le hp hat (mid.coeff hr₀).1 hbc hsg B sB
    (ball R hR le_rfl).1 (ball R hR le_rfl).2
  -- the common error
  let e := D*(t^2*l^2)
  have t0 : 0 ≤ t^2*l^2 := by positivity
  have ne₁ : C₁*t^2 ≤ e := by
    have : C₁*t^2*1 ≤ C₁*t^2*l^2 := mul_le_mul_of_nonneg_left l2 (by positivity)
    have : 0 ≤ K*K*(t^2*l^2) := by positivity
    simp only [e,D]; linarith
  have ne₂ : K*(a*l^2*t) ≤ e := by
    have : K*(a*l^2*t) ≤ K*(K*t*l^2*t) := by gcongr
    have : 0 ≤ C₁*(t^2*l^2) := by positivity
    simp only [e,D]; linarith
  have a3 : a^3/t ≤ K^3*(t^2*l^2) := by
    rw [div_le_iff₀ ht]
    have := pow_le_pow_left₀ hp.le hat 3
    have : K^3*t^3*1 ≤ K^3*t^3*l^2 := mul_le_mul_of_nonneg_left l2 (by positivity)
    linarith
  have aR : a/ε ≤ R := by
    rw [div_le_iff₀ hε]
    have := (lt_div_iff₀ K0).mp h₂
    calc a ≤ K*(R^2) := by rwa [R2]
      _ = R*(R*K) := by ring
      _ ≤ R*ε := mul_le_mul_of_nonneg_left this.le hR.le
  have small' : e+a^3/R^2 ≤ ε*a := by
    rw [R2]
    have h₇ : l^2*t < ε/((D+K^3)*K+1) := by
      have : (Real.log t*R)^2 = l^2*t := by rw [mul_pow,R2,sq_abs]
      rwa [this] at h₆
    have h₈ := (lt_div_iff₀ (by positivity)).mp h₇
    have h₉ : (D+K^3)*(l^2*t)*K ≤ ε := by
      have : 0 ≤ l^2*t := by positivity
      linarith
    calc e+a^3/t ≤ (D+K^3)*(l^2*t)*t := by simp only [e]; linarith
      _ ≤ (D+K^3)*(l^2*t)*(K*a) := by gcongr
      _ = (D+K^3)*(l^2*t)*K*a := by ring
      _ ≤ ε*a := mul_le_mul_of_nonneg_right h₉ hp.le
  have res := ann a R sign b c hp hsg aR h₁.le hbc B mid.value sB ball R e (η*R^2) E v aR le_rfl
    (by positivity) small' sF sv mE (nE.trans ne₁) mQ (nQ.trans ne₂) (mid.defect R hR b2)
  -- the logarithm
  have aleR : a ≤ R := by
    calc a ≤ K*R^2 := by rwa [R2]
      _ = K*R*R := by ring
      _ ≤ R := mul_le_of_le_one_left hR.le (by linarith [(lt_div_iff₀ K0).mp h₇'])
  have lam0 : 0 ≤ 1+Real.log (R/a) := by
    linarith [Real.log_nonneg ((one_le_div hp).mpr aleR)]
  have lam1 : 1+Real.log (R/a) ≤ N*l := by
    have h₇ : Real.log (R/a) ≤ Real.log (K/R) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hp hR,← sq,R2]; exact hta
    have h₈ : Real.log (K/R) = Real.log K+l/2 := by
      rw [Real.log_div K0.ne' hR.ne',Real.log_sqrt ht.le,el]; ring
    have := mul_le_mul_of_nonneg_left hl (Real.log_nonneg hK)
    simp only [N]; linarith
  have fin : C₀*((a*R^2+a^2)*(1+Real.log (R/a))^2+e+a^3/R^2+η*R^2) ≤
      (C₀+1)*Z*(t^2*l^2+η*t) := by
    rw [R2]
    refine (num_matching ht hp hK hl hat lam0 lam1 hD hη hC₀).trans ?_
    have : 0 ≤ Z*(t^2*l^2+η*t) := by positivity
    linarith
  exact ⟨_,g,sF,res.1.weaken hR fin,res.2.1.weaken hR fin,res.2.2.1.weaken hR fin,res.2.2.2⟩

end SteklovLean.Realization.Finite.BridgeTail
