module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # Local differentiation under the genuine angular Haar integral -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Metric Set Filter
local instance localInstance_ce43bc19_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem hasDerivAt_circleIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : ℝ → AddCircle (2 * Real.pi) → E} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hd : ∀ θ σ, σ ∈ U → HasDerivAt (fun t => F t θ) (G σ θ) σ)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ U) :
    HasDerivAt (fun σ => ∫ θ, F σ θ ∂AddCircle.haarAddCircle)
      (∫ θ, G σ₀ θ ∂AddCircle.haarAddCircle) σ₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hσ₀)
  have hs : closedBall σ₀ (δ / 2) ⊆ U := by
    intro x hx
    apply hball
    exact lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
  have hcF (σ : ℝ) (hσ : σ ∈ U) : Continuous (F σ) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id) (fun θ => ⟨hσ, mem_univ θ⟩)
  have hcG (σ : ℝ) (hσ : σ ∈ U) : Continuous (G σ) :=
    hG.comp_continuous (continuous_const.prodMk continuous_id) (fun θ => ⟨hσ, mem_univ θ⟩)
  have hcompact : IsCompact (closedBall σ₀ (δ / 2) ×ˢ (univ : Set (AddCircle (2 * Real.pi)))) :=
    (isCompact_closedBall σ₀ (δ / 2)).prod isCompact_univ
  have hsub : closedBall σ₀ (δ / 2) ×ˢ (univ : Set (AddCircle (2 * Real.pi))) ⊆ U ×ˢ univ :=
    fun p hp => ⟨hs hp.1, hp.2⟩
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image (hG.norm.mono hsub)
  have hbound : ∀ᵐ θ ∂(AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))),
      ∀ σ ∈ closedBall σ₀ (δ / 2), ‖G σ θ‖ ≤ M := by
    filter_upwards with θ
    intro σ hσ
    exact hM ⟨(σ, θ), ⟨hσ, mem_univ θ⟩, rfl⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))))
    (s := closedBall σ₀ (δ / 2)) (bound := fun _ => M)
    (closedBall_mem_nhds σ₀ (by positivity))
    (by filter_upwards [hU.mem_nhds hσ₀] with σ hσ; exact (hcF σ hσ).aestronglyMeasurable)
    ((hcF σ₀ hσ₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcG σ₀ hσ₀).aestronglyMeasurable hbound (integrable_const M)
    (Eventually.of_forall (fun θ σ hσ => hd θ σ (hs hσ)))).2

end Steklov.Realization.Analytic.Holder
