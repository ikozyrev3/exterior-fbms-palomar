module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckGlobalSourceExtension

@[expose] public section

/-! Genuine norm-contracting circle traces of global Holder sources. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_1b35ff7e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalCircleInclusion (s : ℝ) : C(AddCircle (2*Real.pi),GlobalAngularCylinder) :=
  ⟨fun θ => (s,θ),continuous_const.prodMk continuous_id⟩

theorem globalCircleInclusion_isometry (s : ℝ) : Isometry (globalCircleInclusion s) := by
  apply Isometry.of_dist_eq
  intro θ φ
  change max (dist s s) (dist θ φ) = dist θ φ
  rw [dist_self,max_eq_right dist_nonneg]

def globalCircleTraceCLM (α : ℝ≥0) (s : ℝ) :
    Source GlobalAngularCylinder α →L[ℝ] Source (AddCircle (2*Real.pi)) α :=
  nonexpandingSourcePullbackCLM α (globalCircleInclusion s) (globalCircleInclusion_isometry s).lipschitzWith


theorem norm_globalCircleTraceCLM_apply_le {α : ℝ≥0} (s : ℝ) (q : Source GlobalAngularCylinder α) :
    ‖globalCircleTraceCLM α s q‖ ≤ ‖q‖ :=
  norm_nonexpandingSourcePullback_le (globalCircleInclusion s) (globalCircleInclusion_isometry s).lipschitzWith q


end Steklov.Realization.Analytic.Neck
