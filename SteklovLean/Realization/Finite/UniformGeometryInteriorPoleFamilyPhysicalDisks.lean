module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.SelfForceFarHeight

@[expose] public section

/-! Instantiation of the finite interior-pole first-jet estimate from actual
article physical pole disks on the original annulus cylinder. -/

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
namespace SteklovLean.Realization.Finite

/-- Actual target point in the finite-doubling annulus cylinder associated
with a target chart coordinate. The maximum supplies a valid physical point
for every real d; on bounded target windows and sufficiently small positive d
it equals the article's moving-height target exactly. -/
def finiteInteriorPoleFamilyPhysicalTargetPoint (d : ℝ) (x : ℝ × ℝ) :
    HalfCylinder (Real.artanh (Real.sqrt ((1 - d) / 2))) :=
  (⟨max (realizationCriticalHeight d + x.1)
      (Real.artanh (Real.sqrt ((1 - d) / 2))),
      Set.mem_Ici.mpr (le_max_right _ _)⟩,
    (x.2 : AddCircle (2 * Real.pi)))


end SteklovLean.Realization.Finite


