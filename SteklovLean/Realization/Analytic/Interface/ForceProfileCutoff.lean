module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# Input interface: choice of force-profile cutoff

Pinned realization source lines 1192–1195 (§6, Force profiles): an even smooth
nonnegative, nonzero real function supported in (-1,1). Such a function exists: `exists_forceProfileCutoff` in `Analytic.ForceProfileCutoffExists`. These are the actual hypotheses on χ; positivity of Iχ and normalization of
p_F/p_H are not fields and are proved from these hypotheses.
-/

open scoped ContDiff
namespace Steklov.Realization.Analytic.Interface

structure ForceProfileCutoff where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  even : Function.Even χ
  nonneg : ∀ t, 0 ≤ χ t
  nonzero : ∃ t, χ t ≠ 0
  tsupport_subset : tsupport χ ⊆ Set.Ioo (-1) 1

end Steklov.Realization.Analytic.Interface
