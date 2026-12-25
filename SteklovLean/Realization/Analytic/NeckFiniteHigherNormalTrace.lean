module

public import SteklovLean.Realization.Analytic.NeckC2NormalTrace
public import SteklovLean.Realization.Analytic.NeckFiniteHigherAssembly

@[expose] public section

/-! # Uniform genuine normal traces of the original finite higher solution -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_62a6c72a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def finiteHigherNormalTraceCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] CircleC1Jet α :=
  (neckC2NormalTraceCLM (lt_of_lt_of_le zero_lt_one hS) α right).comp
    (finiteHigherPoissonAssemblyCLM hS hα0 hα1)


/-- Exact outward derivative, with the negative sign at the left end and
positive sign at the right end, of the actual compatible finite solution. -/
theorem finiteHigherNormalTraceCLM_derivWithin {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) (f g : CircleC2Jet α)
    (θ : AddCircle (2 * Real.pi)) :
    values (finiteHigherNormalTraceCLM hS hα0 hα1 right (f,g)).val.1 θ =
      (if right then 1 else -1) * derivWithin
        (neckRadialExtension (zero_le_one.trans hS)
          (finiteHigherPoissonAssemblyCLM hS hα0 hα1 (f,g)).val.1 θ)
        (Icc (-S) S) (cylinderEndpoint (lt_of_lt_of_le zero_lt_one hS) right).val :=
  neckC2NormalTraceCLM_derivWithin _ α right _ θ

end Steklov.Realization.Analytic.Neck
