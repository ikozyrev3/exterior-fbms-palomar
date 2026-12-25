module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.VectorBundle.Riemannian

@[expose] public section

/-!
# Topological attachment of a compact cap

The carrier is the actual topological pushout of the original piece and a
compact disk along a supplied boundary parametrization. The pushout has
canonical continuous inclusions, identifies the prescribed seam, and
has the universal property for compatible continuous data. Constructing the
physical boundary parametrization, its smooth atlas and a global metric are
separate obligations; a generic pushout alone is not a smooth surface.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.Types
open Topology
open scoped Manifold

noncomputable section
set_option autoImplicit false
namespace SteklovLean.PhysicalBoundaryCapPushout

universe u
variable {B M C : Type u} [TopologicalSpace B] [TopologicalSpace M]
  [TopologicalSpace C]

/-- The actual topological pushout of the old and cap pieces along a common
boundary parameter space. -/
def attached (i : C(B, M)) (j : C(B, C)) : TopCat.{u} :=
  pushout (TopCat.ofHom i) (TopCat.ofHom j)

/-- Canonical continuous inclusion of the original piece. -/
def oldInclusion (i : C(B, M)) (j : C(B, C)) :
    C(M, attached i j) :=
  (pushout.inl (TopCat.ofHom i) (TopCat.ofHom j)).hom


/-- The actual compact Cartesian cap and its attachment circle. -/
abbrev ClosedCap (R : ℝ) := Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R
abbrev CapRim (R : ℝ) := Metric.sphere (0 : WithLp 2 (ℝ × ℝ)) R

/-- Continuous inclusion of the geometric outer circle into the closed disk. -/
def rimToCap (R : ℝ) : C(CapRim R, ClosedCap R) where
  toFun p := ⟨p.1, by
    exact (Metric.mem_closedBall.mpr (le_of_eq p.property))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val


end SteklovLean.PhysicalBoundaryCapPushout


