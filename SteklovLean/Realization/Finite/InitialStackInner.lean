module

public import SteklovLean.Realization.Finite.ArticleStackingHalfBridges
public import SteklovLean.Realization.Finite.InitialHalfInner

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The inner matching annulus at the half centres of the stacking

The half bridges of the stacking surface carry `halfInnerData` (see `stacking_surface_source`). With
`ρ = √τ`, every such bridge has `ρ² H` of size `τ² |log τ|²` on `ρ < |x| ≤ 3ρ`. The mean curvature
defect of the middle graph, `K (τ |log τ|)²`, enters with one more factor `τ`.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField
set_option autoImplicit false
private abbrev Plane := ℝ × ℝ

/-- **The inner matching annulus of the stacking.** -/
theorem stacking_inner {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {β A r : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
      halfInnerData A r τ a c β B v → ∀ outer : ℝ → Plane → ℝ,
      let ρ := Real.sqrt τ
      let D := halfBridgeOf χ a c B v outer
      ∀ sign : ℝ, |sign| = 1 →
        ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
          BridgeTail.RingBound true β ρ (C*(τ^2*|Real.log τ|^2))
            (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
          ∀ x ∈ BridgeTail.ringP true ρ, ‖x‖ ≤ 3*ρ →
            interpolant D.χ D.a D.k D.c ρ D.B D.gap D.outer sign (x.re,x.im) = g x := by
  let N := max 1 A
  have n1 : 1 ≤ N := le_max_left _ _
  have n2 : A ≤ N := le_max_right _ _
  obtain ⟨C,hC,inner⟩ := half_interpolant hc he hs hn hm n1 hr hβ hβ1
  refine ⟨C*(1+N),by positivity,?_⟩
  filter_upwards [inner,self_mem_nhdsWithin,
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with τ inner ht ht1
  change 0 < τ at ht
  intro a c B v ⟨⟨k,t,mid⟩,ha,h1,h2,h3,hv,sv⟩ outer ρ D sign hsg
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨g,sg,bg,eg⟩ := inner a c k t (N*(τ*|Real.log τ|)^2) B (uncurry B) v ha
    (h1.trans (mul_le_mul_of_nonneg_right n2 ha.le)) (h2.trans (mul_le_mul_of_nonneg_right n2 ht.le))
    (h3.trans (mul_le_mul_of_nonneg_right n2 ha.le)) (fun _ _ => rfl)
    (middleGraph_weaken n2 (mul_le_mul_of_nonneg_right n2 (sq_nonneg _)) (mid β hβ hβ1)) sv
    (halfGapEstimate_mono n2 ha hv) sign hsg outer
  refine ⟨g,sg,bg.weaken hρ ?_,eg⟩
  have h0 : 0 ≤ N*(τ^2*|Real.log τ|^2) := by positivity
  have h4 : N*(τ*|Real.log τ|)^2*τ ≤ N*(τ^2*|Real.log τ|^2) := by
    rw [mul_pow]
    exact mul_le_of_le_one_right h0 ht1.le
  calc _ ≤ C*(τ^2*|Real.log τ|^2+N*(τ^2*|Real.log τ|^2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = _ := by ring

end SteklovLean.Realization.Finite.InitialError
