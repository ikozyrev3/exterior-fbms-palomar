module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveRadialDifferentiation
public import SteklovLean.Realization.Analytic.FilledCylinderRadialBoundary

@[expose] public section

/-! Actual all-positive-c higher Green synthesis; criticality is explicit.
All unchanged functions retain their original definitions. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_ce694ed2_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem continuous_filledCylinderWeightedContinuation_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    Continuous (filledCylinderWeightedContinuation hα c d δ f θ) :=
  (continuous_filledCylinderHigherWeightedSum_positive hα hc hcritical hδ hδ1 f).comp
    ((halfLineRetraction a).continuous.prodMk continuous_const)

theorem continuous_filledCylinderRadialContinuation_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    Continuous (filledCylinderRadialContinuation hα c d δ f θ) :=
  (continuous_filledCylinderRadialDerivativeSum_positive hα hc hcritical hδ hδ1 f).comp
    ((halfLineRetraction a).continuous.prodMk continuous_const)

theorem hasDerivAt_filledCylinderWeightedContinuation_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (ht : a<t) :
    HasDerivAt (filledCylinderWeightedContinuation hα c d δ f θ)
      (filledCylinderRadialContinuation hα c d δ f θ t) t := by
  rw [filledCylinderRadialContinuation_eq_trace hα f θ ht.le]
  have he : filledCylinderWeightedContinuation hα c d δ f θ =ᶠ[𝓝 t]
      (fun x => ∑' n, filledCylinderWeightedRadialTerm hα c d δ f n θ x) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact filledCylinderWeightedContinuation_eq_series hα f θ hx.le
  exact (hasDerivAt_filledCylinderWeightedRadialSum_positive hα hc hcritical hδ hδ1 f θ ht).congr_of_eventuallyEq he

theorem hasDerivWithinAt_filledCylinderWeightedContinuation_boundary_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderWeightedContinuation hα c d δ f θ)
      (filledCylinderRadialContinuation hα c d δ f θ a) (Ici a) a := by
  have hcont := continuous_filledCylinderWeightedContinuation_positive hα hc hcritical hδ hδ1 f θ
  have hrcont := continuous_filledCylinderRadialContinuation_positive hα hc hcritical hδ hδ1 f θ
  have hdif : DifferentiableOn ℝ (filledCylinderWeightedContinuation hα c d δ f θ) (Ioi a) := by
    intro x hx
    exact (hasDerivAt_filledCylinderWeightedContinuation_positive hα hc hcritical hδ hδ1 f θ hx).differentiableAt.differentiableWithinAt
  have he : filledCylinderRadialContinuation hα c d δ f θ =ᶠ[𝓝[>] a]
      deriv (filledCylinderWeightedContinuation hα c d δ f θ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hasDerivAt_filledCylinderWeightedContinuation_positive hα hc hcritical hδ hδ1 f θ hx).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdif hcont.continuousAt.continuousWithinAt
    self_mem_nhdsWithin ((hrcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)


end Steklov.Realization.Analytic
