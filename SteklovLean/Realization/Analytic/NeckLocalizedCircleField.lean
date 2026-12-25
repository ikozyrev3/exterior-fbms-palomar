module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! Actual continuous localized representatives of circle fields known only on inner physical strips. -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_db2f4dee_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def cylinderCircleSliceAt {S : ℝ} (f : C(AngularCylinder S,ℝ)) (s : Icc (-S) S) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => f (s,θ),f.continuous.comp (continuous_const.prodMk continuous_id)⟩


end Steklov.Realization.Analytic.Neck
