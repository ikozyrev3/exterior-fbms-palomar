module

public import SteklovLean.Realization.Analytic.Holder.FiniteCircleHolder

@[expose] public section

/-! # Linearity of actual finite Hölder value/derivative harmonic pairs -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem finiteAngularSource_add {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a b : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    finiteAngularSource s n sine (fun i => a i + b i) α hα =
      finiteAngularSource s n sine a α hα + finiteAngularSource s n sine b α hα := by
  simp only [finiteAngularSource, add_smul, Finset.sum_add_distrib]

theorem finiteAngularSource_smul {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a : ι → ℝ) (c : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    finiteAngularSource s n sine (fun i => c * a i) α hα = c • finiteAngularSource s n sine a α hα := by
  simp only [finiteAngularSource, mul_smul, Finset.smul_sum]

theorem finiteAngularC1Jet_add {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a b : ι → ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    finiteAngularC1Jet s n sine (fun i => a i + b i) α hα =
      finiteAngularC1Jet s n sine a α hα + finiteAngularC1Jet s n sine b α hα := by
  apply Prod.ext
  · exact finiteAngularSource_add s n sine a b α hα
  · dsimp only [finiteAngularC1Jet, finiteAngularDerivativeSource]
    simp_rw [mul_add]
    exact finiteAngularSource_add _ _ _ _ _ α hα

theorem finiteAngularC1Jet_smul {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (a : ι → ℝ) (c : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    finiteAngularC1Jet s n sine (fun i => c * a i) α hα = c • finiteAngularC1Jet s n sine a α hα := by
  apply Prod.ext
  · exact finiteAngularSource_smul s n sine a c α hα
  · dsimp only [finiteAngularC1Jet, finiteAngularDerivativeSource]
    have he : (fun i => (if sine i then (n i : ℝ) else -(n i : ℝ)) * (c * a i)) =
        (fun i => c * ((if sine i then (n i : ℝ) else -(n i : ℝ)) * a i)) := by funext i; ring
    rw [he]
    exact finiteAngularSource_smul _ _ _ _ c α hα

end Steklov.Realization.Analytic.Holder
