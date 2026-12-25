module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback
public import SteklovLean.Realization.Analytic.NeckHolderPairCompatibility

@[expose] public section

/-! The angular reflection fixing the article's half-neck sides phi = ± pi/2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def neckAngularReflectionPoint (S : ℝ) (p : AngularCylinder S) : AngularCylinder S :=
  (p.1,(Real.pi : AddCircle (2*Real.pi))-p.2)

theorem neckAngularReflectionPoint_involution (S : ℝ) (p : AngularCylinder S) :
    neckAngularReflectionPoint S (neckAngularReflectionPoint S p) = p := by
  apply Prod.ext
  · rfl
  · change (Real.pi : AddCircle (2*Real.pi))-((Real.pi : AddCircle (2*Real.pi))-p.2) = p.2
    abel

theorem neckAngularReflectionPoint_isometry (S : ℝ) : Isometry (neckAngularReflectionPoint S) := by
  apply Isometry.of_dist_eq
  intro p q
  change max (dist p.1 q.1) (dist ((Real.pi : AddCircle (2*Real.pi))-p.2) ((Real.pi : AddCircle (2*Real.pi))-q.2)) = _
  rw [dist_eq_norm,show (Real.pi : AddCircle (2*Real.pi))-p.2-((Real.pi : AddCircle (2*Real.pi))-q.2) = q.2-p.2 by abel,
    ← dist_eq_norm,dist_comm]
  exact dist_comm q p

def neckAngularReflectionMap (S : ℝ) : C(AngularCylinder S,AngularCylinder S) :=
  ⟨neckAngularReflectionPoint S,(neckAngularReflectionPoint_isometry S).continuous⟩

def neckAngularReflectionCLM (S : ℝ) (α : ℝ≥0) : AngularSource S α →L[ℝ] AngularSource S α :=
  nonexpandingSourcePullbackCLM α (neckAngularReflectionMap S) (neckAngularReflectionPoint_isometry S).lipschitzWith

theorem neckAngularReflectionCLM_values (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) (p : AngularCylinder S) :
    values (neckAngularReflectionCLM S α q) p = values q (neckAngularReflectionPoint S p) := rfl

theorem neckAngularReflectionCLM_involution (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) :
    neckAngularReflectionCLM S α (neckAngularReflectionCLM S α q) = q := by
  apply source_ext
  intro p
  simp only [neckAngularReflectionCLM_values,neckAngularReflectionPoint_involution]

theorem norm_neckAngularReflectionCLM_apply (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) :
    ‖neckAngularReflectionCLM S α q‖ = ‖q‖ := by
  have h (f : AngularSource S α) : ‖neckAngularReflectionCLM S α f‖ ≤ ‖f‖ :=
    norm_nonexpandingSourcePullback_le (neckAngularReflectionMap S) (neckAngularReflectionPoint_isometry S).lipschitzWith f
  apply le_antisymm (h q)
  simpa only [neckAngularReflectionCLM_involution] using h (neckAngularReflectionCLM S α q)

theorem neckRadialCompatible_angularReflection {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : AngularSource S α) (h : (u,v) ∈ neckRadialCompatibleSubmodule hS α) :
    (neckAngularReflectionCLM S α u,neckAngularReflectionCLM S α v) ∈ neckRadialCompatibleSubmodule hS α := by
  apply (mem_neckRadialCompatibleSubmodule_iff hS _).mpr
  intro θ s t
  exact (mem_neckRadialCompatibleSubmodule_iff hS _).mp h ((Real.pi : AddCircle (2*Real.pi))-θ) s t

theorem neckAngularCompatible_angularReflection (S : ℝ) {α : ℝ≥0}
    (u v : AngularSource S α) (h : (u,v) ∈ neckAngularCompatibleSubmodule S α) :
    (neckAngularReflectionCLM S α u,-neckAngularReflectionCLM S α v) ∈ neckAngularCompatibleSubmodule S α := by
  apply neckAngularCompatible_of_hasDerivAt
  intro t θ
  have hd := (neckAngularCompatible_hasDerivAt S u v h t (Real.pi-θ)).comp θ
    ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ))
  have hf : (fun x : ℝ => values (neckAngularReflectionCLM S α u) (t,(x : AddCircle (2*Real.pi)))) =
      (fun x : ℝ => values u (t,((Real.pi-x : ℝ) : AddCircle (2*Real.pi)))) := by
    funext x
    change values u (t,(Real.pi : AddCircle (2*Real.pi))-(x : AddCircle (2*Real.pi))) = _
    rw [AddCircle.coe_sub]
  rw [hf]
  change HasDerivAt _ (-(values v (t,(Real.pi : AddCircle (2*Real.pi))-(θ : AddCircle (2*Real.pi))))) θ
  simpa only [Function.comp_def,zero_sub,mul_neg_one,AddCircle.coe_sub] using! hd

end Steklov.Realization.Analytic.Neck
