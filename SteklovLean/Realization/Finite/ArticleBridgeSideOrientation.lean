module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.StackingSameGapRibbonCycles

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! Which physical edge of a half bridge is on the right.

In the actual half-centre frame the chart coordinate `y` increases with the
azimuth, at every centre and for both interfaces. A sheet boundary arc
between neighbouring windows therefore joins the edge `true` (`y > 0`) of one
centre to the edge `false` (`y < 0`) of the next. `physicalSideLabels` is the
dart labelling with this property. The older `sideLabels` does not have it:
it gives equal signs to both ends of an arc between the two interfaces. -/

noncomputable section
set_option autoImplicit false
open Set

namespace SteklovLean.Realization.Finite


namespace DistinctRibbon

variable {n m : ℕ}

/-- Darts labelled by the physical edge from which the next sheet arc starts:
`true` is the edge on the side of increasing azimuth. -/
def physicalSideLabels : SameGapBandDart n m ≃ Fin (n + m) × Bool :=
  let a : SameGapBandDart n m ≃ (Fin n ⊕ Fin m) × Bool := {
    toFun
      | .lower i => (.inl i, false)
      | .firstUpper i => (.inl i, true)
      | .secondUpper j => (.inr j, true)
      | .upper j => (.inr j, false)
    invFun
      | (.inl i, false) => .lower i
      | (.inl i, true) => .firstUpper i
      | (.inr j, true) => .secondUpper j
      | (.inr j, false) => .upper j
    left_inv d := by cases d <;> rfl
    right_inv x := by rcases x with ⟨(_ | _), (_ | _)⟩ <;> rfl }
  a.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))


end DistinctRibbon

end SteklovLean.Realization.Finite
