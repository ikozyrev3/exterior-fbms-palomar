module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.AnnulusCylinder
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! Simultaneous separation of actual article pregluing patches from the
finite interface-center neighborhoods supplied by distinct-gap placement. -/

noncomputable section
namespace SteklovLean.Realization.Finite

open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)

/-- The actual boundary point of the rotational annulus at angle `θ`. -/
def articleAnnulusBoundaryCenter (c : ℝ) (θ : Real.Angle) : ExteriorAmbient :=
  annulusCylinderPosition c
    ((⟨Real.artanh c, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici (Real.artanh c)), θ)


end SteklovLean.Realization.Finite


