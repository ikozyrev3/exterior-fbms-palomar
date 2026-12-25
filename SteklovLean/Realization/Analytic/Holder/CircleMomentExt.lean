module

public import SteklovLean.Realization.Analytic.Holder.CircleFourierExt
public import SteklovLean.Realization.Analytic.Holder.CircleMoments

@[expose] public section

/-! # Real moment uniqueness for continuous circle functions -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
variable (T : ℝ) [Fact (0 < T)]

theorem circleReal_eq_zero_of_angularMoments (f : C(AddCircle T, ℝ))
    (h : ∀ (sine : Bool) (n : ℕ), angularMoment T f sine (n : ℤ) = 0) : f = 0 := by
  apply circleReal_eq_of_nonneg_fourierCoeff_eq T
  intro n
  have hc := h false n
  have hs := h true n
  rw [angularMoment_fourierCoeff T f.continuous] at hc hs
  simp only [Bool.false_eq_true, ite_false, ite_true] at hc hs
  have hz : fourierCoeff (fun θ => (f θ : ℂ)) (n : ℤ) = 0 := by
    apply Complex.ext
    · exact hc
    · exact neg_eq_zero.mp hs
  rw [hz]
  simp [fourierCoeff]

end Steklov.Realization.Analytic.Holder
