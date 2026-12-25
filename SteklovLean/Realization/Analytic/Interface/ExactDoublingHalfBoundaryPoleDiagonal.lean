module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import SteklovLean.Realization.Analytic.FilledDoublingParameters

@[expose] public section

/-! Exact §4 input for the regular diagonal of the boundary pole on a
positive-genus doubling sheet.  This is the regular value of the source pole
`P_ϑ`, before the physical-radius correction in §7.  The interface contains
no `d`-limit and no entry of the geometric matrix `K`.

Source: `lem:poles` and `lem:bkernel`, especially the boundary-kernel formula
at lines 550--563 and the local logarithmic expansion at lines 478--483. -/

noncomputable section
namespace Steklov.Realization.Analytic.Interface

/-- Absolutely convergent diagonal regularization of the shifted boundary
Fourier kernel relative to its logarithmic `K₀` singularity.  Summability on
the exact doubling indices is proved in the analytic adapter. -/
def articleBoundaryPoleRegularSeriesCorrection (a : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) -
    1 / (((n + 1 : ℕ) : ℝ) + a))

/-- The absolutely convergent part of the boundary kernel `K_a` after its
universal logarithmic singularity `log |1-exp(iθ)|` has been removed. The
remaining harmonic `1/n` series is represented by the explicit logarithm,
not by an unconditional `tsum` at the boundary. -/
def articleBoundaryPoleKernelSeriesCorrection (a : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∑' n : ℕ,
    (1 / ((n + 1 : ℕ) : ℝ) -
      1 / (((n + 1 : ℕ) : ℝ) + a)) *
        Holder.circleCosine (2 * Real.pi) ((n + 1 : ℕ) : ℤ) θ

/-- The §4 regular diagonal of the actual source boundary-pole field along
the exact doubling path.  `halfPolesOfAngles` in `Analytic.FullPoleFieldInstance` constructs it; it does not assume any
geometric `d K` limit. -/
structure ExactDoublingHalfBoundaryPoleRegularDiagonal where
  regularDiagonal : ℝ → ℝ
  regularDiagonal_eq : ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
    regularDiagonal d = filledDoublingC d / (2 * d) +
      (articleBoundaryPoleRegularSeriesCorrection
          (filledDoublingC d - Real.sqrt (1 - (filledDoublingC d) ^ 2)) +
        articleBoundaryPoleRegularSeriesCorrection
          (filledDoublingC d + Real.sqrt (1 - (filledDoublingC d) ^ 2))) / 2

end Steklov.Realization.Analytic.Interface
