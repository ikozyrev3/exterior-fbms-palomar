module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # Longitudinal differentiation of actual angular Fourier coefficients
Joint continuity on a compact angular circle gives a uniform local derivative
bound. The derivative is passed under normalized Haar integration, not assumed.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Metric Set
local instance localInstance_342293cb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Differentiation under the angular Haar integral follows from joint
continuity of the actual derivative and compactness of the circle. -/
theorem hasDerivAt_circleIntegral_of_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : ℝ → AddCircle (2 * Real.pi) → E}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hd : ∀ (θ : AddCircle (2 * Real.pi)) (σ : ℝ), HasDerivAt (fun t => F t θ) (G σ θ) σ)
    (σ₀ : ℝ) :
    HasDerivAt (fun σ => ∫ θ, F σ θ ∂AddCircle.haarAddCircle)
      (∫ θ, G σ₀ θ ∂AddCircle.haarAddCircle) σ₀ := by
  have hcompact : IsCompact (closedBall σ₀ 1 ×ˢ (univ : Set (AddCircle (2 * Real.pi)))) :=
    (isCompact_closedBall σ₀ 1).prod isCompact_univ
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hG.norm.continuousOn
  have hcF (σ : ℝ) : Continuous (F σ) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hcG (σ : ℝ) : Continuous (G σ) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have hbound : ∀ᵐ θ ∂(AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))),
      ∀ σ ∈ closedBall σ₀ 1, ‖G σ θ‖ ≤ M := by
    filter_upwards with θ
    intro σ hσ
    exact hM (show ‖G σ θ‖ ∈ (fun p : ℝ × AddCircle (2 * Real.pi) => ‖G p.1 p.2‖) ''
      (closedBall σ₀ 1 ×ˢ (univ : Set (AddCircle (2 * Real.pi)))) from
      ⟨(σ, θ), ⟨hσ, mem_univ θ⟩, rfl⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))))
    (s := closedBall σ₀ 1) (bound := fun _ => M)
    (closedBall_mem_nhds σ₀ (by norm_num))
    (Filter.Eventually.of_forall (fun σ => (hcF σ).aestronglyMeasurable))
    ((hcF σ₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcG σ₀).aestronglyMeasurable hbound (integrable_const M)
    (Filter.Eventually.of_forall (fun θ σ _ => hd θ σ))).2


end Steklov.Realization.Analytic.Holder
