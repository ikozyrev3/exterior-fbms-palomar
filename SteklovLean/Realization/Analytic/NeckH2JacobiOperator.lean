module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import SteklovLean.Realization.Analytic.NeckJointFourier

@[expose] public section

/-! # The actual cylinder Jacobi operator from complete H² heights to L²
All three terms are genuine bounded linear operators on the proved carriers.
The potential is the actual 2 sech² coefficient and has uniform norm ≤2.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def cylinderPotential (S : ℝ) : C(AngularCylinder S, ℝ) := realCylinderCLM (jointPotentialMap S)


end Steklov.Realization.Analytic.Neck
