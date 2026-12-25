module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Order.Filter

@[expose] public section

/-!
# Input interface: exact finite-doubling zero-force data

Pinned realization source lines 696–699 and 723, and lines 748–759, item 1
of Theorem `thm:finitedoubling`: for the zero-force exact data, the coupling
constant `Γ` is positive and the full-centre offsets satisfy
`x_i = O(d log(1/d))` and `log τ = -Γ/d + O(log(1/d))` as `d → 0+`.
This interface records those two scalar estimates, with one constant uniform
over the finite centre index. The estimates are proved for the balanced data by `pathOffsets` in `Analytic.DoublingInstance`; no chart, receiver-circle, or geometric conclusion
is a field. The article cut radius `R = (5/2)√τ` is separately defined in §7,
source line 932.
-/

open Filter Topology

namespace Steklov.Realization.Analytic.Interface

structure ExactDoublingCentreOffsets (ι : Type*) where
  shift : ℝ → ι → ℝ
  waistScale : ℝ → ℝ
  coupling : ℝ
  coupling_pos : 0 < coupling
  C : ℝ
  C_pos : 0 < C
  shift_bound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
    ∀ i, |shift d i| ≤ C * (d * Real.log (1/d))
  waistScale_pos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < waistScale d
  waistScale_log_bound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
    |Real.log (waistScale d) + coupling/d| ≤ C * Real.log (1/d)


end Steklov.Realization.Analytic.Interface
