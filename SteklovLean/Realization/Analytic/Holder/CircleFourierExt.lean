module

public import SteklovLean.Realization.Analytic.Holder.CircleSynthesis

@[expose] public section

/-! # Actual continuous circle functions are determined by Fourier readings -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
variable (T : ℝ) [Fact (0 < T)]

theorem circleContinuous_eq_of_fourierCoeff_eq (f g : C(AddCircle T, ℂ))
    (h : ∀ n : ℤ, fourierCoeff f n = fourierCoeff g n) : f = g := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
  apply fourierBasis.repr.injective
  ext n
  simpa only [fourierBasis_repr, fourierCoeff_toLp] using h n

theorem circleReal_eq_of_nonneg_fourierCoeff_eq (f g : C(AddCircle T, ℝ))
    (h : ∀ n : ℕ, fourierCoeff (fun θ => (f θ : ℂ)) (n : ℤ) =
      fourierCoeff (fun θ => (g θ : ℂ)) (n : ℤ)) : f = g := by
  let F : C(AddCircle T, ℂ) := ⟨fun θ => (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let G : C(AddCircle T, ℂ) := ⟨fun θ => (g θ : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have he : F = G := circleContinuous_eq_of_fourierCoeff_eq T F G (by
    intro n
    cases n with
    | ofNat n => exact h n
    | negSucc n =>
      change fourierCoeff (fun θ => (f θ : ℂ)) (Int.negSucc n) = fourierCoeff (fun θ => (g θ : ℂ)) (Int.negSucc n)
      have hn : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hn, circle_fourierCoeff_real_neg, circle_fourierCoeff_real_neg, h])
  ext θ
  exact Complex.ofReal_injective (congrArg (fun H : C(AddCircle T, ℂ) => H θ) he)

end Steklov.Realization.Analytic.Holder
