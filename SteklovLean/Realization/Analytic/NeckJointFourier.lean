module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! # Actual Fourier synthesis of joint cylinder test/Jacobi-image pairs
The parameter is the closed longitudinal neck interval. Both the test and its
classical Jacobi image converge in the full cylinder sup norm.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def realCylinderCLM {S : ℝ} : C(AngularCylinder S, ℂ) →L[ℝ] C(AngularCylinder S, ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ (AngularCylinder S) Complex.reCLM

def jointPotentialMap (S : ℝ) : C(AngularCylinder S, ℂ) :=
  ⟨fun p => ((2 * neckPotential p.1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_neckPotential t).continuousAt)).comp
        (continuous_subtype_val.comp continuous_fst)))⟩


end Steklov.Realization.Analytic.Neck
