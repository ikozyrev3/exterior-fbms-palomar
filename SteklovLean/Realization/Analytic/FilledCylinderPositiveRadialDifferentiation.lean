module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveSum
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveRadialDerivative
public import SteklovLean.Realization.Analytic.FilledCylinderRadialDifferentiation

@[expose] public section

/-! Actual all-positive-c higher Green synthesis; criticality is explicit.
All unchanged functions retain their original definitions. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_2090fe88_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem hasDerivWithinAt_filledCylinderWeightedRadialTerm_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (n : ℕ) (θ : AddCircle (2*Real.pi)) (ht : a≤t) :
    HasDerivWithinAt (filledCylinderWeightedRadialTerm hα c d δ f n θ)
      (filledCylinderRealRadialDerivativeTerm hα c d δ f n θ t) (Ici a) t := by
  have h := ((hasDerivWithinAt_filledCylinderWeightedMode_positive hα hc hcritical hδ hδ1 f false (n+2) (by omega) ht).mul_const
    (circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) θ)).add
    ((hasDerivWithinAt_filledCylinderWeightedMode_positive hα hc hcritical hδ hδ1 f true (n+2) (by omega) ht).mul_const
      (circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) θ))
  apply h.congr
  · intro x _
    dsimp [filledCylinderWeightedRadialTerm]
    ring
  · dsimp [filledCylinderWeightedRadialTerm]
    ring

theorem hasDerivAt_filledCylinderWeightedRadialSum_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (ht : a<t) :
    HasDerivAt (fun x => ∑' n, filledCylinderWeightedRadialTerm hα c d δ f n θ x)
      (filledCylinderRadialDerivativeSum hα c d δ f (⟨t,ht.le⟩,θ)) t := by
  have hderiv : ∀ n y, y∈Ioi a → HasDerivAt (filledCylinderWeightedRadialTerm hα c d δ f n θ)
      (filledCylinderRealRadialDerivativeTerm hα c d δ f n θ y) y := by
    intro n y hy
    exact (hasDerivWithinAt_filledCylinderWeightedRadialTerm_positive hα hc hcritical hδ hδ1 f n θ hy.le).hasDerivAt
      (Ici_mem_nhds hy)
  have hb : ∀ n y, y∈Ioi a → ‖filledCylinderRealRadialDerivativeTerm hα c d δ f n θ y‖≤
      filledCylinderDerivativeMajorant f n := by
    intro n y hy
    exact filledCylinderRadialDerivativeTerm_bound_positive hα hc hcritical hδ hδ1 f n (⟨y,by change a≤y; exact hy.le⟩,θ)
  have hbase : a+1∈Ioi a := by change a<a+1; linarith
  have hs0 : Summable (fun n => filledCylinderWeightedRadialTerm hα c d δ f n θ (a+1)) :=
    summable_filledCylinderHigherWeightedTerm_positive hα hc hcritical hδ hδ1 f (⟨a+1,by change a≤a+1; exact hbase.le⟩,θ)
  exact hasDerivAt_tsum_of_isPreconnected (summable_filledCylinderDerivativeMajorant hα f)
    isOpen_Ioi (convex_Ioi a).isPreconnected hderiv hb hbase hs0 ht


end Steklov.Realization.Analytic
