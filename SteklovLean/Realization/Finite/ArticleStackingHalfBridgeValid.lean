module

public import SteklovLean.Realization.Finite.ArticleCollarHeight
public import SteklovLean.Realization.Finite.ArticleHalfGapContinuity
public import SteklovLean.Realization.Finite.ArticleStackingRectangles

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Half bridges of the stacking built from a middle graph, a half gap and the
two outer sheets are valid for small waists. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField ScaledHolder

private abbrev Plane := ℝ × ℝ

/-- The bridge data with the trace-free coefficient of its middle graph. -/
def halfBridgeOf (χ : ℝ → ℝ) (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ)
    (outer : ℝ → Plane → ℝ) : StackHalfBridge where
  χ := χ
  a := a
  k := articleBridgeMiddleGraphTraceFreeCoefficient B
  c := c
  B := B
  gap := gapPlane v
  outer := outer

theorem eventually_halfBridge_valid {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := Real.sqrt t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a c α : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → Plane → ℝ),
    0 < a → t ≤ K*a → a ≤ K*t → |c| ≤ K*a →
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) →
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 → Continuous (Function.uncurry B) →
    (∀ x ∈ halfCollar ρ, articleInitialErrorMatchingRadius t ≤ physicalRadiusFlatDisplacement x →
      physicalRadiusFlatDisplacement x ≤ 4*ρ → |Function.uncurry B x| ≤ ρ) →
    halfGapEstimate K t a c α v →
    (∀ sign, ContinuousOn (outer sign) (halfAnnulus ρ) ∧ ∀ y ∈ halfAnnulus ρ, |outer sign y| ≤ ρ) →
    (∀ y ∈ halfAnnulus ρ, outer (-1) y < outer 1 y) →
    (halfBridgeOf χ a c B v outer).valid ρ ∧
      range ((halfBridgeOf χ a c B v outer).rectangle ρ) =
        extendedPatch χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B (gapPlane v)
          outer := by
  have hlim : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [eventually_core_data K hK,eventually_ordered_disjoint K hK,eventually_gap_lower hK,
    eventually_bridgeHeightBounds hK,self_mem_nhdsWithin,
    hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/32)] with t H D L Hb ht hsm
  change 0 < t at ht
  intro R ρ χ hc he hs hn hm a c α B v outer ha hw haw hca hB hM hz hC hBρ hv ho hlt
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/32 at hsm
  obtain ⟨hcore,hk,hb,hr,hsmall⟩ := H χ hc he hs hn hm a c α B ha haw hca hB hM hz
  have hd := D χ hc he hs hn hm a c α B (gapPlane v) outer ha hw haw hca hB hM hz
    (fun x hx => L a c α v ha haw hca hv ⟨x.1,x.2⟩ (halfCollar_complex ht hx))
    (fun x hx hu => hlt x (halfCollar_outer pos hx hu))
  have hg := halfGapEstimate_continuous ht (by change 2*ρ ≤ 1; linarith) ha hv
  have hcollar (d : ℝ) (hd : |d| = 1) := collar_interpolant_embedding pos hsmall
    (tailHeight_continuous hc he hs hn hm ha hk hb hr hd B hC)
    (tail := tailHeight χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c d B)
    (plateau := articlePregluingPlateauGraph d (Function.uncurry B) (gapPlane v))
    (by
      unfold articlePregluingPlateauGraph
      exact hC.continuousOn.add (continuousOn_const.mul hg)) (ho d).1
  obtain ⟨emb,eq⟩ := (extendedRectangle_geometry hc he hs hn hm ha hk hb hr B hsmall
    (gapPlane v) outer hcore hcollar hd)
  exact ⟨⟨⟨hc,he,hs,hn,hm⟩,⟨ha,hk,hb,hr⟩,
    Hb χ hc he hs hn hm a c α B v outer ha haw hca hB hM hz hv hBρ
      (fun d _ => (ho d).2),emb⟩,eq⟩

end SteklovLean.Realization.Finite.BridgeScale
