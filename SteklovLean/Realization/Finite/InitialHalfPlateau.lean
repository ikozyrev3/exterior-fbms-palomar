module

public import SteklovLean.Realization.Finite.InitialHalfInner

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Curvature of the plateau graph at a half centre
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
private abbrev Plane := ℝ × ℝ

/-- The plateau graph `B ± v` has curvature of size `τ² |log τ|²` on the whole ring. -/
theorem half_plateau {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α K r₀ : ℝ}
    (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c k t η : ℝ) (B : Plane → ℝ)
      (v : ℂ → ℝ), 0 < a → τ ≤ K*a → a ≤ K*τ → |c| ≤ K*a →
      BridgeTail.MiddleGraph true α K r₀ k t η B →
      ContDiffOn ℝ ∞ v (BridgeTail.ringP true (Real.sqrt τ)) → halfGapEstimate K τ a c α v →
      ∀ sign : ℝ, |sign| = 1 →
        BridgeTail.RingBound true α (Real.sqrt τ) (C*(τ^2*|Real.log τ|^2+η*τ))
          (fun x => (Real.sqrt τ)^2*BridgeTail.graphCurv true (fun x => pull B x+sign*v x) x) := by
  have n1 : 1 ≤ 28*K := by linarith
  have n4 : K ≤ 28*K := by linarith
  obtain ⟨C,hC,inner⟩ := BridgeTail.inner_matching hc he hs hn hm n1 hr₀ true ha ha1 1 2
  refine ⟨C,hC,?_⟩
  filter_upwards [inner,self_mem_nhdsWithin] with τ inner ht
  intro a c k t η B v hp hτa haτ hβ mid sv hgap sign hsg
  change 0 < τ at ht
  obtain ⟨mQ,nQ⟩ := BridgeTail.half_gap_ring ht (by linarith) hp ha ha1 hgap
  have hc' : |(0:ℝ)|+|c| ≤ 28*K*a := by
    rw [abs_zero,zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp.le)
  obtain ⟨_,_,_,_,bound,_⟩ := inner a 0 c sign k t η B v hp
    (hτa.trans (mul_le_mul_of_nonneg_right n4 hp.le))
    (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)) hc' hsg (middleGraph_mono n4 mid) sv mQ nQ
  exact bound

end SteklovLean.Realization.Finite.InitialError
