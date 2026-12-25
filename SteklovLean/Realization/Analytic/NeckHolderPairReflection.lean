module

public import SteklovLean.Realization.Analytic.NeckHolderPairCompatibility
public import SteklovLean.Realization.Analytic.NeckHolderReflection

@[expose] public section

/-! # Reflection preserves the actual closed pair compatibility with the chain-rule sign -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_cf832cc0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckRadialCompatible_reflection {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (h : (u,v) ∈ neckRadialCompatibleSubmodule hS α) :
    (neckReflectionCLM S α u, -neckReflectionCLM S α v) ∈ neckRadialCompatibleSubmodule hS α := by
  apply (mem_neckRadialCompatibleSubmodule_iff hS _).mpr
  intro θ x y
  let rx : Icc (-S) S := (neckReflectionPoint S (x,θ)).1
  let ry : Icc (-S) S := (neckReflectionPoint S (y,θ)).1
  let G := neckSourceHeightSliceCLM S α θ v
  have hi : intervalIntegralCLM (by linarith : -S ≤ S) x.val y.val
      (neckSourceHeightSliceCLM S α θ (-neckReflectionCLM S α v)) =
      ∫ t in x.val..y.val, -intervalExtension (show -S ≤ S by linarith) G (-t) := by
    change (∫ t in x.val..y.val, intervalExtension (show -S ≤ S by linarith)
      (neckSourceHeightSliceCLM S α θ (-neckReflectionCLM S α v)) t) = _
    apply intervalIntegral.integral_congr
    intro t ht
    have hm : t ∈ Icc (-S) S := uIcc_subset_Icc x.property y.property ht
    have hn : -t ∈ Icc (-S) S := by constructor <;> linarith [hm.1,hm.2]
    rw [show intervalExtension (show -S ≤ S by linarith)
        (neckSourceHeightSliceCLM S α θ (-neckReflectionCLM S α v)) t =
        (neckSourceHeightSliceCLM S α θ (-neckReflectionCLM S α v)) ⟨t,hm⟩ from
      intervalExtension_on_interval _ _ ⟨t,hm⟩]
    change (neckSourceHeightSliceCLM S α θ (-neckReflectionCLM S α v)) ⟨t,hm⟩ =
      -intervalExtension (show -S ≤ S by linarith) G (-t)
    rw [show intervalExtension (show -S ≤ S by linarith) G (-t) = G ⟨-t,hn⟩ from
      intervalExtension_on_interval _ G ⟨-t,hn⟩]
    rfl
  have he := (mem_neckRadialCompatibleSubmodule_iff hS (u,v)).mp h θ rx ry
  change values u (ry,θ)-values u (rx,θ) =
    ∫ t in (-x.val)..(-y.val), intervalExtension (show -S ≤ S by linarith) G t at he
  change values u (ry,θ)-values u (rx,θ) = _
  rw [hi, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
  rw [intervalIntegral.integral_symm (-y.val) (-x.val)] at he
  exact he

theorem neckAngularCompatible_reflection (S : ℝ) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (h : (u,v) ∈ neckAngularCompatibleSubmodule S α) :
    (neckReflectionCLM S α u, neckReflectionCLM S α v) ∈ neckAngularCompatibleSubmodule S α := by
  apply neckAngularCompatible_of_hasDerivAt
  intro t θ
  let rt : Icc (-S) S := (neckReflectionPoint S (t,(θ : AddCircle (2 * Real.pi)))).1
  exact neckAngularCompatible_hasDerivAt S u v h rt θ

end Steklov.Realization.Analytic.Neck
