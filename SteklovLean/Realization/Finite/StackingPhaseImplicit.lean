module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Realization.Finite.StackingRatioForce

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual phase partial derivative satisfies Mathlib's implicit
function theorem hypothesis, deduced from the genuine full derivative. -/
theorem stackingFiniteRatioForce_phase_isInvertible (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ((fderiv ℝ (stackingFiniteRatioForce n m v) 0).comp
      (ContinuousLinearMap.inr ℝ ℝ (StackingFinitePhases n m))).IsInvertible := by
  have hd := ((stackingFiniteRatioForce_contDiffAt n m v hinj hsep).differentiableAt
    (by simp)).hasFDerivAt
  have hpart : HasFDerivAt (fun x => stackingFiniteRatioForce n m v (0,x))
      ((fderiv ℝ (stackingFiniteRatioForce n m v) 0).comp
        (ContinuousLinearMap.inr ℝ ℝ (StackingFinitePhases n m))) 0 := by
    convert! hd.comp 0 (ContinuousLinearMap.inr ℝ ℝ (StackingFinitePhases n m)).hasFDerivAt using 1
  have he := hpart.unique (stackingFiniteRatioForce_phase_hasFDerivAt n m v hsep)
  rw [he]
  exact ContinuousLinearMap.isInvertible_equiv


end SteklovLean.Realization.Finite


