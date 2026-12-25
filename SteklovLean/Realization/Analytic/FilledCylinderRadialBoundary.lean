module

public import SteklovLean.Realization.Analytic.FilledCylinderRadialDifferentiation

@[expose] public section

/-! Genuine one-sided radial derivative of the actual higher sum at the
lower end, derived from interior differentiation and continuous traces. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck

def filledCylinderWeightedContinuation {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  filledCylinderHigherWeightedSum hα c d δ f (halfLineRetraction a t,θ)

def filledCylinderRadialContinuation {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  filledCylinderRadialDerivativeSum hα c d δ f (halfLineRetraction a t,θ)

theorem continuous_filledCylinderWeightedContinuation {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    Continuous (filledCylinderWeightedContinuation hα c d δ f θ) :=
  (continuous_filledCylinderHigherWeightedSum hα hc hd hδ hδ1 f).comp
    ((halfLineRetraction a).continuous.prodMk continuous_const)

theorem continuous_filledCylinderRadialContinuation {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    Continuous (filledCylinderRadialContinuation hα c d δ f θ) :=
  (continuous_filledCylinderRadialDerivativeSum hα hc hd hδ hδ1 f).comp
    ((halfLineRetraction a).continuous.prodMk continuous_const)

theorem filledCylinderWeightedContinuation_eq_series {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (ht : a≤t) :
    filledCylinderWeightedContinuation hα c d δ f θ t=
      ∑' n, filledCylinderWeightedRadialTerm hα c d δ f n θ t := by
  unfold filledCylinderWeightedContinuation filledCylinderHigherWeightedSum
  apply tsum_congr
  intro n
  dsimp [filledCylinderHigherWeightedTerm,filledCylinderWeightedRadialTerm]
  rw [halfLineRetraction_eq ht]

theorem filledCylinderRadialContinuation_eq_trace {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (ht : a≤t) :
    filledCylinderRadialContinuation hα c d δ f θ t=
      filledCylinderRadialDerivativeSum hα c d δ f (⟨t,ht⟩,θ) := by
  have he : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
  unfold filledCylinderRadialContinuation
  rw [he]

theorem hasDerivAt_filledCylinderWeightedContinuation {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (ht : a<t) :
    HasDerivAt (filledCylinderWeightedContinuation hα c d δ f θ)
      (filledCylinderRadialContinuation hα c d δ f θ t) t := by
  rw [filledCylinderRadialContinuation_eq_trace hα f θ ht.le]
  have he : filledCylinderWeightedContinuation hα c d δ f θ =ᶠ[𝓝 t]
      (fun x => ∑' n, filledCylinderWeightedRadialTerm hα c d δ f n θ x) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact filledCylinderWeightedContinuation_eq_series hα f θ hx.le
  exact (hasDerivAt_filledCylinderWeightedRadialSum hα hc hd hδ hδ1 f θ ht).congr_of_eventuallyEq he

theorem hasDerivWithinAt_filledCylinderWeightedContinuation_boundary {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderWeightedContinuation hα c d δ f θ)
      (filledCylinderRadialContinuation hα c d δ f θ a) (Ici a) a := by
  have hcont := continuous_filledCylinderWeightedContinuation hα hc hd hδ hδ1 f θ
  have hrcont := continuous_filledCylinderRadialContinuation hα hc hd hδ hδ1 f θ
  have hdif : DifferentiableOn ℝ (filledCylinderWeightedContinuation hα c d δ f θ) (Ioi a) := by
    intro x hx
    exact (hasDerivAt_filledCylinderWeightedContinuation hα hc hd hδ hδ1 f θ hx).differentiableAt.differentiableWithinAt
  have he : filledCylinderRadialContinuation hα c d δ f θ =ᶠ[𝓝[>] a]
      deriv (filledCylinderWeightedContinuation hα c d δ f θ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hasDerivAt_filledCylinderWeightedContinuation hα hc hd hδ hδ1 f θ hx).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdif hcont.continuousAt.continuousWithinAt
    self_mem_nhdsWithin ((hrcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)

end Steklov.Realization.Analytic
