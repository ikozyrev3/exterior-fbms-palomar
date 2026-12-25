module

public import SteklovLean.Realization.Analytic.FilledGreenSingularDecomposition

@[expose] public section

/-! Split the reflected boundary logarithm from the quotient Green kernel.
After both the direct and reflected logarithms are removed, the remainder is
continuous on the entire closed filled cylinder. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_980819ab_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def filledGreenLogContinuousPartOnCircle (c d a t s : ℝ)
    (ψ : AddCircle (2 * Real.pi)) : ℝ :=
  filledZeroGreen c d a t s +
    2 * filledFirstGreen c a t s * circleCosine (2 * Real.pi) 1 ψ +
    2 * filledGreenAngularRemainder c d a t s ψ +
    (Real.exp (-|t-s|) + Real.exp (-(t+s-2*a))) *
      circleCosine (2 * Real.pi) 1 ψ


theorem filledGreenLogRegularPart_eq_reflected_singular_add_continuous
    {c d a t s θ : ℝ} (ht : a ≤ t) (hs : a ≤ s) :
    filledGreenLogRegularPart c d a t s θ =
      filledGreenLogSingularReal (2*a-t) s θ +
        filledGreenLogContinuousPartOnCircle c d a t s (θ : AddCircle (2*Real.pi)) := by
  have hrad : |2*a-t-s| = t+s-2*a := by
    rw [abs_of_nonpos]
    · ring
    · linarith
  have hcos : circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi)) = Real.cos θ := by
    simpa only [Nat.cast_one, one_mul] using circleCosine_nat_real 1 θ
  unfold filledGreenLogRegularPart filledGreenLogSingularReal filledGreenLogContinuousPartOnCircle
  rw [hrad, hcos]
  ring

theorem filledGreenLogRegularPartOnCircle_eq_reflected_singular_add_continuous
    {c d a t s : ℝ} (ht : a ≤ t) (hs : a ≤ s)
    (ψ : AddCircle (2*Real.pi)) :
    filledGreenLogRegularPartOnCircle c d a t s ψ =
      filledGreenLogSingularOnCircle (2*a-t) s ψ +
        filledGreenLogContinuousPartOnCircle c d a t s ψ := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective ψ
  calc
    filledGreenLogRegularPartOnCircle c d a t s ψ =
        filledGreenLogRegularPartOnCircle c d a t s (θ : AddCircle (2*Real.pi)) := by rw [hθ]
    _ = filledGreenLogRegularPart c d a t s θ :=
      filledGreenLogRegularPartOnCircle_coe c d a t s θ
    _ = filledGreenLogSingularReal (2*a-t) s θ +
        filledGreenLogContinuousPartOnCircle c d a t s (θ : AddCircle (2*Real.pi)) :=
      filledGreenLogRegularPart_eq_reflected_singular_add_continuous ht hs
    _ = filledGreenLogSingularOnCircle (2*a-t) s ψ +
        filledGreenLogContinuousPartOnCircle c d a t s ψ := by rw [← hθ,
          filledGreenLogSingularOnCircle_coe]

theorem filledFullGreenKernel_direct_reflected_log_decomposition_circle
    {c d a t s : ℝ} (hc : 1/2 ≤ c) (hc1 : c ≤ 1) (hd : d ≤ 1/2)
    (ht : a ≤ t) (hs : a ≤ s) (hts : t ≠ s)
    (θ φ : AddCircle (2*Real.pi)) :
    filledFullGreenKernel c d a t s θ φ =
      (filledGreenLogSingularOnCircle t s (θ-φ) +
        filledGreenLogSingularOnCircle (2*a-t) s (θ-φ) +
        filledGreenLogContinuousPartOnCircle c d a t s (θ-φ)) / (2*Real.pi) := by
  rw [filledFullGreenKernel_log_singular_decomposition_circle hc hc1 hd ht hs hts θ φ,
    filledGreenLogRegularPartOnCircle_eq_reflected_singular_add_continuous ht hs]
  ring


/-! Quantitative adapter for the continuous Green remainder. The exact
integral decomposition above recovers it from the full Green convolution and
the two logarithmic singular convolutions. -/

end Steklov.Realization.Analytic
