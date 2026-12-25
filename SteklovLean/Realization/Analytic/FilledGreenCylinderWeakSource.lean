module

public import SteklovLean.Realization.Analytic.FilledFullGreenKernel

@[expose] public section

/-! Weak point-source identities for the literal full filled Green kernel on
the flat cylinder, assembled from exact angular moments and radial jumps. -/

noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Holder Set Neck

local instance localInstance_c03be291_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem filledFullGreenKernel_symm (c d a t s : ℝ)
    (θ φ : AddCircle (2*Real.pi)) :
    filledFullGreenKernel c d a t s θ φ = filledFullGreenKernel c d a s t φ θ := by
  have hcos (n : ℤ) :
      circleCosine (2*Real.pi) n (θ-φ) =
        circleCosine (2*Real.pi) n (φ-θ) := by
    rw [circleCosine_sub, circleCosine_sub]
    ring
  have htail : (∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s *
        circleCosine (2*Real.pi) (n+2) (θ-φ)) =
      ∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a s t *
        circleCosine (2*Real.pi) (n+2) (φ-θ) := by
    apply tsum_congr
    intro n
    rw [filledHigherGreen_symm, hcos]
  unfold filledFullGreenKernel
  rw [filledZeroGreen_symm, filledFirstGreen_symm, htail, hcos 1]


end Steklov.Realization.Analytic
