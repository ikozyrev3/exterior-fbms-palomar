module

public import SteklovLean.Realization.Finite.NativeScaledLogJets
public import SteklovLean.Realization.Finite.NativeSmoothHolder

@[expose] public section

/-! The full normalized Green error with the smooth affine jet removed. -/
noncomputable section
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- Remove only the smooth affine jet. The logarithmic summand is retained
literally, including its value and first derivative at the centre. -/
def nativeErrorWithSmoothJetRemoved (p : ℝ × ℝ) (z x : ArticlePoleCoordinates) : ℝ :=
  nativeScaledError p x -
    (nativeScaledRemainder p z + fderiv ℝ (nativeScaledRemainder p) z (x-z))

theorem nativeErrorWithSmoothJetRemoved_eq (p : ℝ × ℝ) (z : ArticlePoleCoordinates) :
    nativeErrorWithSmoothJetRemoved p z =
      nativeScaledLogTerm p + affineRemainderAt (nativeScaledRemainder p) z := by
  funext x
  simp only [nativeErrorWithSmoothJetRemoved, nativeScaledError_decomposition,
    Pi.add_apply, affineRemainderAt]
  ring


end SteklovLean.Realization.Finite


