module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.FilledHigherPositiveRegularity
public import SteklovLean.Realization.Analytic.FilledHigherWeightedRegularity

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! Actual all-positive-c higher Green synthesis; criticality is explicit.
All unchanged functions retain their original definitions. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_25b47381_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


theorem filledHigherWeightedValue_derivative_bound_positive {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |δ*filledHigherWeightedValue k c d δ a q t+filledHigherWeightedFirst k c d δ a q t|≤65*A/k := by
  have hk0 : 0<k := by linarith
  have h0 := filledHigherPotential_weighted_frequency_bound_positive hk hc hcritical hδ hδ1 hA htt hq hdecay
  have h1 := filledHigherPotential_first_weighted_bound_positive hk hc hcritical hδ hδ1 hA htt hq hdecay
  have h0' : |filledHigherWeightedValue k c d δ a q t|≤16*A/k^2 := by
    simpa only [filledHigherWeightedValue,abs_mul,abs_of_pos (Real.exp_pos (δ*t))] using h0
  have h1' : |filledHigherWeightedFirst k c d δ a q t|≤49*A/k := by
    simpa only [filledHigherWeightedFirst,abs_mul,abs_of_pos (Real.exp_pos (δ*t))] using h1
  have hm : |δ*filledHigherWeightedValue k c d δ a q t|≤16*A/k^2 := by
    rw [abs_mul,abs_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_right hδ1 (abs_nonneg _)).trans (by simpa using h0')
  have hden : 16*A/k^2≤16*A/k := by
    apply div_le_div_of_nonneg_left (by positivity) hk0
    nlinarith only [hk,sq_nonneg (k-1)]
  have h := abs_add_le (δ*filledHigherWeightedValue k c d δ a q t)
    (filledHigherWeightedFirst k c d δ a q t)
  have : 16*A/k+49*A/k=65*A/k := by ring
  linarith only [h,hm,hden,h1',this]


end Steklov.Realization.Analytic
