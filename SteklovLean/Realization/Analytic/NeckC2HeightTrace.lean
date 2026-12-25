module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckC2NormalTrace

@[expose] public section

/-! Genuine height trace into compatible circle C2 jets on every cylinder slice. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_68fbfeb0_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def neckC2HeightTraceCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S) :
    NeckC2HolderJet hS α →L[ℝ] CircleC2Jet α :=
  let R := neckCircleRestrictionCLM S α t
  let i := (neckC2JetSubmodule hS α).subtypeL
  let C := sourceToContinuousCLM α
  let A := ((C.comp R).comp ((neckC2CoordinateCLM S α 0).comp i)).prod
    (((C.comp R).comp ((neckC2CoordinateCLM S α 2).comp i)).prod
      (R.comp ((neckC2CoordinateCLM S α 5).comp i)))
  A.codRestrict (circleC2JetSubmodule α) (fun U => by
    apply (mem_circleC2JetSubmodule_iff _).mpr
    exact ⟨neckC2HolderJet_angular_hasDerivAt U t,neckC2HolderJet_angular_first_angular_hasDerivAt U t⟩)


theorem norm_neckC2HeightTraceCLM_apply_le {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (t : Icc (-S) S) (U : NeckC2HolderJet hS α) :
    ‖neckC2HeightTraceCLM hS α t U‖ ≤ ‖U‖ := by
  have hc (j : Fin 6) : ‖neckCircleRestrictionCLM S α t (neckC2CoordinateCLM S α j U.val)‖ ≤ ‖U‖ :=
    (norm_neckCircleRestrictionCLM_apply_le S α t _).trans (norm_neckC2CoordinateLinear_le S α j U.val)
  have h0 : ‖sourceToContinuousCLM α (neckCircleRestrictionCLM S α t U.val.1)‖ ≤ ‖U‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro θ
    exact (abs_values_le_norm (neckCircleRestrictionCLM S α t U.val.1) θ).trans (hc 0)
  have h2 : ‖sourceToContinuousCLM α (neckCircleRestrictionCLM S α t U.val.2.2.1)‖ ≤ ‖U‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro θ
    exact (abs_values_le_norm (neckCircleRestrictionCLM S α t U.val.2.2.1) θ).trans (hc 2)
  exact max_le h0 (max_le h2 (hc 5))


end Steklov.Realization.Analytic.Neck
