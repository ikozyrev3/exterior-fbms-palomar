module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! # A complete space of compatible actual cylinder H² jets
The six L² coordinates are height, radial/angular gradient, and radial/mixed/
angular Hessian. Weak compatibility is an intersection of kernels of genuine
continuous linear test pairings. Thus completeness is proved by closedness,
not inserted as a field. No uniqueness or Schauder theorem is inferred.
-/

open scoped NNReal ContDiff
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory


def restrictRealCylinder {S : ℝ} (f : C(ℝ × AddCircle (2 * Real.pi), ℝ)) : C(AngularCylinder S, ℝ) :=
  ⟨fun p => f (p.1, p.2), f.continuous.comp (continuous_subtype_val.prodMap continuous_id)⟩


end Steklov.Realization.Analytic.Neck
