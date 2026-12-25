module

public import SteklovLean.HalfSpaceW22Extension

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

/-!
# The coordinate axes of the plane

`coordinateAxis i` is the `i`th standard vector of the coordinate plane. The module contains no
statement on weak derivatives.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceW22SeamClosure

open SteklovLean
open SteklovLean.WeakDeriv
open SteklovLean.HalfSpaceW22Extension

noncomputable def coordinateAxis (i : Fin 2) : CoordinatePlane :=
  fun j ↦ if i = j then 1 else 0

@[simp] theorem coordinateAxis_apply (i j : Fin 2) : coordinateAxis i j = if i = j then 1 else 0 := by
  rfl


end SteklovLean.HalfSpaceW22SeamClosure

section AxiomCheck


end AxiomCheck
