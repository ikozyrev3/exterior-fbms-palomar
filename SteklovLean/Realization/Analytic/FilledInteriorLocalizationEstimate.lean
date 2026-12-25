module

public import SteklovLean.Realization.Analytic.FilledDriftNeumannSchauder

@[expose] public section

/-! A genuine interior unit-chart estimate with radially localized Jacobi
forcing and a tunable global-norm remainder. Angular localization and
replacement of the global scalar bound are separate obligations. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledJacobiNeumann_schauder_norm_bound {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a A : ℝ} (U : FilledC2HolderJet a α),
      (∀ θ, filledJetRobinValue 0 U θ=0) → 0 ≤ A → (∀ p, |values (U.val 0) p| ≤ A) →
      ‖U‖ ≤ C*(‖filledJetJacobiSource hα1.le U‖+A) := by
  obtain ⟨C,hC,hbound⟩ := filledDriftNeumann_schauder_norm_bound hα hα1
  refine ⟨C,hC,?_⟩
  intro a A U hB hA hv
  have he := hbound (c := 0) (by norm_num) (by norm_num) U hB hA hv
  simpa only [filledNeumannDriftJacobiSource,mul_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_smul,add_zero] using he


end Steklov.Realization.Analytic
