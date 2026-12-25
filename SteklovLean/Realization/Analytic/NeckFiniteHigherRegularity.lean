module

public import SteklovLean.Realization.Analytic.NeckFiniteHigherAssembly

@[expose] public section

/-! # Uniform closed C²,alpha control of the original higher Dirichlet solution
The compatible jet has genuine endpoint derivatives, by the generic closed
jet derivative theorems. No scaled or geometric norm equivalence is asserted.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_517d86cc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def finiteHigherPoissonBound (α : ℝ≥0) : ℝ :=
  2*poissonC2HolderConstant α + 36*poissonExponentialRemainderBound α + 12*poissonCorrectionJetBound α

theorem norm_finiteHigherPoissonAssembly_apply_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α) :
    ‖finiteHigherPoissonAssemblyCLM hS hα0 hα1 (f,g)‖ ≤ finiteHigherPoissonBound α*‖(f,g)‖ :=
  ((finiteHigherPoissonAssemblyCLM hS hα0 hα1).le_opNorm (f,g)).trans
    (mul_le_mul_of_nonneg_right (norm_finiteHigherPoissonAssemblyCLM_le hS hα0 hα1) (norm_nonneg _))


end Steklov.Realization.Analytic.Neck
