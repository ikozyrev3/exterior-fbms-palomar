module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import SteklovLean.Realization.Analytic.NeckFlatInteriorAngularContribution
public import SteklovLean.Realization.Analytic.NeckHigherInteriorRadialAngular

@[expose] public section

/-! Explicit real periodic lifts of the original height, first derivatives, and reconstructed second derivatives. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def higherInteriorGlobalFlatSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) : Source GlobalAngularCylinder α :=
  neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)

def higherInteriorHeightLift {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (q : AngularSource S α) (p : ℝ × ℝ) : ℝ :=
  continuedHigherAngularHeight (show 0 ≤ S by linarith) q p.1 (p.2 : AddCircle (2*Real.pi))

def higherInteriorRadialLift {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (p : ℝ × ℝ) : ℝ :=
  continuedHigherRadialDerivativeCircle hS hα0 q p.1 (p.2 : AddCircle (2*Real.pi))

def higherInteriorAngularLift {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (p : ℝ × ℝ) : ℝ :=
  continuedHigherTangentialDerivativeCircle hS hα0 q p.1 (p.2 : AddCircle (2*Real.pi))

def higherInteriorRRLift {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) (p : ℝ × ℝ) : ℝ :=
  globalFlatInteriorRadialContribution S (higherInteriorGlobalFlatSource hS hα0 hα1 q) p.1 (p.2 : AddCircle (2*Real.pi))

def higherInteriorMixedLift {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) (p : ℝ × ℝ) : ℝ :=
  globalFlatInteriorMixedContribution S (higherInteriorGlobalFlatSource hS hα0 hα1 q) p.1 (p.2 : AddCircle (2*Real.pi))

def higherInteriorAALift {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) (p : ℝ × ℝ) : ℝ :=
  globalFlatInteriorAngularContribution S (higherInteriorGlobalFlatSource hS hα0 hα1 q) p.1 (p.2 : AddCircle (2*Real.pi))


end Steklov.Realization.Analytic.Neck
