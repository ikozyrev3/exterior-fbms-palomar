module

public import Mathlib
public import SteklovLean.Realization.Finite.BridgeCurvatureLemma
public import SteklovLean.Realization.Finite.ForcedTailRing
public import SteklovLean.Realization.Finite.InnerAnnulus

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the interpolation between the bridges and the plateaus.** For small `t`, waists `K⁻¹ t ≤ a ≤ K t` and gradients `|β| ≤ K a` the tail of
the forced bridge, the plateau graph `B ± v` and their interpolation on `√t ≤ r ≤ 4√t` satisfy the hypothesis of `ring_operator`. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail

/-- `X` is `U R²`-close to the model tail in the scaled `C^{4,α}` norm of the ring. -/
def TailClose (half : Bool) (α U R a b c sign : ℝ) (B : ℝ × ℝ → ℝ) (X : ℂ → ℝ) : Prop :=
  MemScaledHolder (matchingRing half R) 4 α R (fun x => X x - forcedTail half a b c sign B x) ∧
    scaledHolderNorm (matchingRing half R) 4 α R (fun x => X x - forcedTail half a b c sign B x) ≤ U * R ^ 2

theorem TailClose.congr {half : Bool} {α U R a b c sign : ℝ} {B : ℝ × ℝ → ℝ} {X Y : ℂ → ℝ} (h : TailClose half α U R a b c sign B X)
    (e : EqOn Y X (matchingRing half R)) : TailClose half α U R a b c sign B Y := by
  have e' : EqOn (fun x => Y x - forcedTail half a b c sign B x) (fun x => X x - forcedTail half a b c sign B x) (matchingRing half R) :=
    fun x hx => by simp only [e hx]
  exact ⟨h.1.congr e'.symm, by unfold scaledHolderNorm; rw [eScaledHolderNorm_congr _ _ _ _ e']; exact h.2⟩

/-- `F` is the graph of the forced bridge over the ring. -/
def IsBridgeTail (half : Bool) (χ : ℝ → ℝ) (R a k b c sign : ℝ) (B : ℝ × ℝ → ℝ) (F : ℂ → ℝ) : Prop :=
  ∀ x ∈ matchingRing half R, ∃ σ : ℝ, 1 < sign * σ ∧ forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
    (∀ s, 0 ≤ sign * s → forcedRadius half χ a k b c x.arg s = ‖x‖ → s = σ) ∧
    let X := rawPoint half a k (fun u v => B (u, v)) σ x.arg + forceVector χ a b c σ x.arg
    X 0 = x.re ∧ X 1 = x.im ∧ X 2 = F x

/-- A bridge tail is determined on the ring by the bridge. -/
theorem IsBridgeTail.eqOn {half : Bool} {χ : ℝ → ℝ} {R a k b c sign : ℝ} {B : ℝ × ℝ → ℝ} {F F' : ℂ → ℝ} (h : IsBridgeTail half χ R a k b c sign B F)
    (h' : IsBridgeTail half χ R a k b c sign B F') : EqOn F F' (matchingRing half R) := by
  intro x hx
  obtain ⟨s, _, _, u, _, _, e⟩ := h x hx
  obtain ⟨s', g', r', _, _, _, e'⟩ := h' x hx
  obtain rfl := u s' (by linarith) r'
  exact e.symm.trans e'

theorem matching_close {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) (p q : ℝ) :
    ∃ U : ℝ, K ^ 2 ≤ U ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c sign k s η : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a → |sign| = 1 →
      MiddleGraph half α K r₀ k s η B →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      ∃ F : ℂ → ℝ, IsBridgeTail half χ (Real.sqrt t) a k b c sign B F ∧
        let G := fun x : ℂ => pull B x + sign * v x
        TailClose half α U (Real.sqrt t) a b c sign B F ∧ TailClose half α U (Real.sqrt t) a b c sign B G ∧
        TailClose half α U (Real.sqrt t) a b c sign B (physicalPregluingBlend (p * Real.sqrt t) (q * Real.sqrt t) F G) := by
  have K0 : 0 < K := by linarith
  obtain ⟨ε₁, C₁, hε₁, hC₁, tail⟩ := forced_tail_ring hc he hs hn hm (show 0 < 8 * K by linarith) hK half ha ha1
  obtain ⟨L, hL, logt⟩ := log_tail_bound ha ha1 half
  obtain ⟨P, hP, bs⟩ := blend_size half ha ha1 p q
  let W := C₁ + K ^ 2 + L * K ^ 3
  have hW : K ^ 2 ≤ W := by have : 0 < L * K ^ 3 := by positivity
                            simp only [W]; linarith
  have W0 : 0 ≤ W := (by positivity : 0 ≤ K ^ 2).trans hW
  refine ⟨P * W, hW.trans (le_mul_of_one_le_left W0 hP), ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hlog : Tendsto (fun t => (Real.log t * Real.sqrt t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t => Real.log t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [Real.sqrt_eq_rpow]
      exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
    simpa using this.pow 2
  have small (d : ℝ) (hd : 0 < d) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < d := hlim.eventually (gt_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin, small _ (show 0 < min 1 r₀ / 16 by positivity), (eventually_lt_nhds hε₁).filter_mono nhdsWithin_le_nhds,
    small (1 / (2 * K)) (by positivity), hlog.eventually (gt_mem_nhds one_pos)] with t ht h₁ h₂ h₃ h₄
  intro a b c sign k s η B v hp hat hbc hsg mid mQ nQ
  change 0 < t at ht
  set R := Real.sqrt t with hRd
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  have R2 : R ^ 2 = t := Real.sq_sqrt ht.le
  have b1 : 16 * R ≤ 1 := by linarith [min_le_left 1 r₀]
  have b2 : 16 * R ≤ r₀ := by linarith [min_le_right 1 r₀]
  have t1 : t ≤ 1 := by rw [← R2]; exact pow_le_one₀ hR.le (by linarith)
  have hu := matching_unique half hR
  have bn := mid.ball_norm (R := 16 * R) (by positivity) (by linarith) (by linarith)
  obtain ⟨E, mE, nE, _, g⟩ := tail t a k b c sign ht h₂.le hp hat (mid.coeff hr₀).1 hbc hsg B (mid.smooth.mono (ball_subset_ball b2)) bn.1 bn.2
  have hq : a / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR]
    have := (lt_div_iff₀ (by positivity)).mp h₃
    calc a ≤ K * R ^ 2 := by rwa [R2]
      _ = R * (2 * K) * R / 2 := by ring
      _ ≤ 1 * R / 2 := by gcongr
      _ = _ := by ring
  obtain ⟨ml, nl⟩ := logt a R hp hR hq
  let T := forcedTail half a b c sign B
  let G := fun x : ℂ => pull B x + sign * v x
  have eF : (fun x => (T x + E x) - T x) = E := by ext x; simp
  have eG : (fun x => G x - T x) = fun x => sign * ((v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) +
      (articleCatenoidLogTail a ‖x‖ - articleCatenoidTail a ‖x‖)) := by
    ext x; simp only [G, T, forcedTail, pull, articleCatenoidTail]; ring
  have mF : MemScaledHolder (matchingRing half R) 4 α R (fun x => (T x + E x) - T x) := by rw [eF]; exact mE
  have l0 : 0 < L * K ^ 3 * t := by positivity
  have nF : scaledHolderNorm (matchingRing half R) 4 α R (fun x => (T x + E x) - T x) ≤ W * t := by
    rw [eF]
    refine nE.trans ?_
    have : C₁ * t ^ 2 ≤ C₁ * t := mul_le_mul_of_nonneg_left (by nlinarith) hC₁.le
    have : 0 ≤ K ^ 2 * t := by positivity
    simp only [W]; linarith
  have mG : MemScaledHolder (matchingRing half R) 4 α R (fun x => G x - T x) := by
    rw [eG]; exact (mQ.add ml hu).const_smul hu sign
  have nG : scaledHolderNorm (matchingRing half R) 4 α R (fun x => G x - T x) ≤ W * t := by
    rw [eG]
    refine (scaledHolderNorm_smul _ hu (mQ.add ml hu) sign).le.trans ?_
    rw [Real.norm_eq_abs, hsg, one_mul]
    refine (add_estimate hu mQ ml).trans ((add_le_add nQ nl).trans ?_)
    have e1 : |Real.log t| ^ 2 * t ≤ 1 := by
      have : (Real.log t * R) ^ 2 = |Real.log t| ^ 2 * t := by rw [mul_pow, R2, sq_abs]
      rw [← this]; exact h₄.le
    have e2 : K * (a * |Real.log t| ^ 2 * t) ≤ K ^ 2 * t := by
      calc K * (a * |Real.log t| ^ 2 * t) = K * (a * (|Real.log t| ^ 2 * t)) := by ring
        _ ≤ K * (K * t * 1) := by gcongr
        _ = _ := by ring
    have e3 : L * a ^ 3 / R ^ 2 ≤ L * K ^ 3 * t := by
      rw [R2, div_le_iff₀ ht]
      calc L * a ^ 3 ≤ L * (K * t) ^ 3 := by gcongr
        _ = L * K ^ 3 * t * (t * t) := by ring
        _ ≤ L * K ^ 3 * t * (1 * t) := by gcongr
        _ = _ := by ring
    have : 0 ≤ C₁ * t := by positivity
    simp only [W]; linarith
  obtain ⟨m, n⟩ := bs R (W * t) _ _ hR mF nF mG nG
  have eB : (fun x => physicalPregluingBlend (p * R) (q * R) (fun x => T x + E x) G x - T x) =
      physicalPregluingBlend (p * R) (q * R) (fun x => (T x + E x) - T x) (fun x => G x - T x) := by
    ext x; simp only [physicalPregluingBlend]; ring
  rw [← eB] at m n
  have up : W * t ≤ P * W * R ^ 2 := by rw [R2, mul_assoc]; exact le_mul_of_one_le_left (by positivity) hP
  exact ⟨fun x => T x + E x, g, ⟨mF, nF.trans up⟩, ⟨mG, nG.trans up⟩, m, n.trans (le_of_eq (by rw [R2, mul_assoc]))⟩


end Steklov.Realization.Analytic.Jets
