module

public import SteklovLean.Realization.Analytic.NeckClosedC2JacobiOperator
public import SteklovLean.Realization.Analytic.NeckHigherClosedC2Operator

@[expose] public section

/-! Exact source equation and genuine boundary traces of the closed higher C2,alpha operator. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

theorem higherClosedC2CLM_jacobi {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    neckClosedC2JacobiCLM (show 0 ≤ S by linarith) hα1.le (higherClosedC2CLM hS hα0 hα1 q) =
      angularHighSourceCLM α hα1.le q := by
  apply source_ext
  intro p
  rw [neckClosedC2JacobiCLM_values]
  change values (higherClosedRadialHessianSource hS hα0 hα1 q) p+
    (values (higherAngularFlatSource hS hα0 hα1.le q) p-values (higherClosedRadialHessianSource hS hα0 hα1 q) p)+
    2*neckPotential p.1.val*higherAngularSum (show 0 ≤ S by linarith) q p = _
  rw [higherAngularFlatSource_values,angularHighSourceCLM_apply]
  ring


end Steklov.Realization.Analytic.Neck
