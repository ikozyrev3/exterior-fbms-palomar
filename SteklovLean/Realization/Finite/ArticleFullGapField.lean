module

public import SteklovLean.Realization.Finite.ArticleFullGapLower
public import SteklovLean.Realization.Finite.ArticleFullOrder

@[expose] public section

noncomputable section
open Topology Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000


variable {U V : Type} [Fintype U] [Fintype V] {u τ d : ℝ} {A : FiniteDoublingData u U V}

def fullGraphs.outer (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (j : U)
    (s : ℝ) := h.graph hu hu1 (if s < 0 then 0 else 1) j

/-- The order of the actual outer sheets suffices for embedding the
interpolation. The error of approximation on the outer collar is not
needed for this topological conclusion. -/
theorem fullGraphs.extended (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {u d : ℝ} {A : FiniteDoublingData u U V}
    (hu : 0 < u) (hu1 : u < 1) (h : fullGraphs A t d), h.ordered → ∀ j : U,
    let R := articleInitialErrorMatchingRadius t
    let ρ := articleInitialErrorRho t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a b c α : ℝ) (B : ℝ × ℝ → ℝ),
    0 < a → a ≤ K*t → |b|+|c| ≤ K*a →
    MemScaledHolder (ball 0 R) 6 α R B →
    scaledHolderNorm (ball 0 R) 6 α R B ≤ K*R^2 →
    fderiv ℝ B 0 = 0 → Continuous B →
    ∀ gap, fullGapEstimate K t a b c α gap →
    let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
    let P := fullExtendedPatch χ a k b c ρ (curry B) gap (h.outer hu hu1 j)
    let F := fullExtendedMap χ a k b c ρ (curry B) gap (h.outer hu hu1 j)
    IsClosedEmbedding F ∧ range F = P ∧ IsPathConnected P ∧ IsCompact P := by
  filter_upwards [eventually_full_extended K hK,eventually_full_gap_lower hK,
    self_mem_nhdsWithin] with t H L ht
  intro u d A hu hu1 h hord j R ρ χ hc he hs hn hm a b c α B ha haw hca hB hM hz hC gap hv
  refine H χ hc he hs hn hm a b c α (curry B) ha haw hca hB hM hz gap (h.outer hu hu1 j)
    hC (fullGapEstimate_continuous ht ha hv) ?_
    (fun x hx => ha.trans_le (L a b c α gap ha haw hca hv x hx)) ?_
  · intro s _
    exact (h hu hu1 (if s < 0 then 0 else 1) j).choose_spec.choose_spec.2.1
  · intro x hx hx'
    simpa [fullGraphs.outer,show ¬(1:ℝ) < 0 by norm_num] using hord hu hu1 j x hx hx'

end SteklovLean.Realization.Finite.BridgeScale
