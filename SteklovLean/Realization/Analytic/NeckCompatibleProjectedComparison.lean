module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.NeckCompatibleMomentEquation

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface

@[expose] public section

/-! # Uniqueness of arbitrary compatible nonconstant solutions with common data -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_5505ac4c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckCompatibleJacobiSlice_sub {S : ℝ} {hS0 : 0 ≤ S} {α : ℝ≥0}
    (U V : NeckC2HolderJet hS0 α) (t : Icc (-S) S) :
    neckCompatibleJacobiSlice (U-V) t = neckCompatibleJacobiSlice U t-neckCompatibleJacobiSlice V t := by
  apply ContinuousMap.ext
  intro θ
  change (values U.val.2.2.2.1 (t,θ)-values V.val.2.2.2.1 (t,θ)) +
    (values U.val.2.2.2.2.2 (t,θ)-values V.val.2.2.2.2.2 (t,θ)) +
    2*neckPotential t.val*(values U.val.1 (t,θ)-values V.val.1 (t,θ)) =
      (values U.val.2.2.2.1 (t,θ)+values U.val.2.2.2.2.2 (t,θ)+2*neckPotential t.val*values U.val.1 (t,θ))-
      (values V.val.2.2.2.1 (t,θ)+values V.val.2.2.2.2.2 (t,θ)+2*neckPotential t.val*values V.val.1 (t,θ))
  ring

theorem neckMomentContinuation_sub {S : ℝ} (hS0 : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (sine : Bool) (n : ℤ) (t : ℝ) :
    neckMomentContinuation hS0 (u-v) sine n t = neckMomentContinuation hS0 u sine n t-neckMomentContinuation hS0 v sine n t := by
  change values (neckAngularMomentSourceCLM S α sine n (u-v)) (Set.projIcc (-S) S (by linarith) t) = _
  rw [map_sub]
  rfl


end Steklov.Realization.Analytic.Neck
