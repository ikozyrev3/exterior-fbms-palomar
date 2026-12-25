module

public import SteklovLean.Realization.Finite.ArticleMatchedOriented
public import SteklovLean.Realization.Finite.InitialFullInner

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The inner matching annuli of the doubling, uniformly on the force ball

All hypotheses of `doubling_half_inner` and `doubling_full_inner` hold for the matched data of the
doubling with forces `|F| ≤ d²`.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField
set_option autoImplicit false
set_option maxHeartbeats 1000000
private abbrev Plane := ℝ × ℝ

/-- The full centres of the matched data stay in a fixed window. -/
theorem matched_centres (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        ∀ i, |(((referenceData γ b d z).fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1 := by
  obtain ⟨_,_,_,e,he,hdata⟩ := Classical.choose_spec (estimates γ b)
  filter_upwards [hdata,he.eventually_lt_const one_pos] with d a he' F hF z hz j
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (a F hF).2.1
  have ho := ((doublingCoordinateDifference_abs_le z.val
    (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 j).trans (hdev.trans he'.le)
  change |doublingOffset z.val j - 0| ≤ 1 at ho
  change |realizationCriticalHeight d + doublingOffset z.val j - realizationCriticalHeight d| ≤ 1
  simpa using ho

/-- **The inner matching annuli of the doubling.** With `ρ = √τ`, every interpolation of a half
bridge and of a full bridge has `ρ² H` of size `τ² |log τ|²` on `ρ < |x| ≤ 3ρ`, uniformly for forces
`|F| ≤ d²`. -/
theorem doubling_inner (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K L : ℝ}
    (hK : 0 < K) (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let ρ := Real.sqrt τ
      (∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → Plane → ℝ,
        let a := τ*A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        ∃ g : ℂ → ℝ, BridgeTail.ringJet false ρ g ∧
          BridgeTail.RingBound false α ρ (C*(τ^2*|Real.log τ|^2))
            (fun x => ρ^2*BridgeTail.graphCurv false g x) ∧
          ∀ x ∈ BridgeTail.ringP false ρ, ‖x‖ ≤ 3*ρ →
            fullInterpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient (curry B))
              (a/l*finiteDoublingFullRadialForce d A i) (a/l*finiteDoublingFullAngularForce d A i)
              ρ (curry B) gap outer sign (x.re,x.im) = g x) ∧
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α L j B v →
        ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → Plane → ℝ,
        let a := τ*A.boundaryWeight j
        ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
          BridgeTail.RingBound true α ρ (C*(τ^2*|Real.log τ|^2))
            (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
          ∀ x ∈ BridgeTail.ringP true ρ, ‖x‖ ≤ 3*ρ →
            interpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient B)
              (a*finiteDoublingBoundaryForce d A j/u) ρ B (gapPlane v) outer sign (x.re,x.im) = g x := by
  obtain ⟨C₁,h₁,half⟩ := doubling_half_inner hc he hs hn hm hL ha ha1
  obtain ⟨C₂,ε,h₂,hε,full⟩ := doubling_full_inner (ZMod γ) (ZMod b) hc he hs hn hm hK ha ha1
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [full,win,matched_centres γ b,reference_weights γ b,waist_eventually gp half,
    waist_eventually gp ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d full win cen wt half small hd hd1 F hF z hz u A τ ρ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨hv,_,_,_,hp,_,_,_,_,_,_,hsep,_⟩ := win F hF z hz
  have t0 : 0 ≤ τ^2*|Real.log τ|^2 := by positivity
  constructor
  · intro i B gap hdata sign hsg outer a l
    obtain ⟨g,sg,bg,eg⟩ := full τ ht (small _ hv).le A hp (cen F hF z hz) hsep i B gap
      ((wt F hF z hz).1 i).1 hdata sign hsg outer
    exact ⟨g,sg,bg.weaken hρ (mul_le_mul_of_nonneg_right (by linarith) t0),eg⟩
  · intro j B v hdata sign hsg outer a
    obtain ⟨g,sg,bg,eg⟩ := half _ hv d hd hd1.le A hp j B v hdata sign hsg outer
    exact ⟨g,sg,bg.weaken hρ (mul_le_mul_of_nonneg_right (by linarith) t0),eg⟩

end SteklovLean.Realization.Finite.InitialError
