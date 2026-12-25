module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Compactness tools for intrinsic collars. Time is restricted to the original
side before applying compactness, so no compatibility of metric continuations
on positive times is needed. These results do not construct the collar map. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace SteklovLean.CompactOneSidedCollar

abbrev OldTime := Iic (0 : ℝ)

variable {B M : Type*} [TopologicalSpace B] [TopologicalSpace M]


end SteklovLean.CompactOneSidedCollar


