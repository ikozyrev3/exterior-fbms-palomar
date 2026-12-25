module

public import SteklovLean.Realization.Analytic.FilledGreenSingularDecomposition
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfBoundaryPoleDiagonal
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfCentreAngles

@[expose] public section

/-!
# Input interface: exact positive-genus half-boundary pole values

The diagonal is the regularized §4 value from `lem:poles` and `lem:bkernel`.
For distinct half centres, the source boundary-kernel formula is written as
the zero mode, the logarithmic `K₀` term, and the absolutely convergent
shifted-series corrections. The conditional harmonic series is represented
by `filledGreenLogSingularOnCircle`, rather than by an unconditional `tsum`.
This interface records only those exact §4 identities on the exact-doubling
path; it contains no `d`-limit and no geometric matrix `K`.

Source: `lem:poles` and `lem:bkernel`, pinned lines 467--483 and 550--563;
exact half-centre angles come from the finite-doubling data of §5.
-/

namespace Steklov.Realization.Analytic.Interface

/-- Actual regularized values of the §4 half-boundary pole family at its
exact positive-genus half centres. The diagonal is separately regularized;
off the diagonal, `regularValue` is the actual field value of the source pole
at the receiving boundary centre. -/
structure ExactDoublingHalfBoundaryPoleRegularMatrix (b : ℕ)
    extends ExactDoublingHalfCentreAngles b where
  diagonal : ExactDoublingHalfBoundaryPoleRegularDiagonal
  regularValue : ℝ → Fin b → Fin b → ℝ
  regularValue_eq_diagonal : ∀ d i,
    regularValue d i i = diagonal.regularDiagonal d
  regularValue_eq_offDiagonal_kernel : ∀ (d : ℝ), 0 < d → d ≤ 1 / 2 →
    ∀ i j, i ≠ j →
      regularValue d i j =
        filledDoublingC d / (2 * d) +
          filledGreenLogSingularOnCircle 0 0 (angle d i - angle d j) +
          (articleBoundaryPoleKernelSeriesCorrection
              (filledDoublingC d -
                Real.sqrt (1 - (filledDoublingC d) ^ 2))
              (angle d i - angle d j) +
            articleBoundaryPoleKernelSeriesCorrection
              (filledDoublingC d +
                Real.sqrt (1 - (filledDoublingC d) ^ 2))
              (angle d i - angle d j)) / 2

end Steklov.Realization.Analytic.Interface
