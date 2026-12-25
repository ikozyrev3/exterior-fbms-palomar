module

public import SteklovLean.Realization.Analytic.FilledHigherDerivativeBounds

@[expose] public section

/-! Genuine weighted higher-mode jets and frequency-uniform Lipschitz bounds. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

def filledHigherWeightedValue (k c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*filledHigherPotential k c d a q t

def filledHigherWeightedFirst (k c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*filledHigherPotentialDerivative k c d a q t


theorem filledHigherWeightedValue_derivative_bound {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |δ*filledHigherWeightedValue k c d δ a q t+filledHigherWeightedFirst k c d δ a q t|≤65*A/k := by
  have hk0 : 0<k := by linarith
  have h0 := filledHigherPotential_weighted_frequency_bound hk hc hd hδ hδ1 hA htt hq hdecay
  have h1 := filledHigherPotential_first_weighted_bound hk hc hd hδ hδ1 hA htt hq hdecay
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
