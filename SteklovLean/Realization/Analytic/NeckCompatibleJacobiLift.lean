module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.NeckCompatibleMomentEquation
public import SteklovLean.Realization.Analytic.NeckTestOperator

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface

@[expose] public section

/-! # The compatible coordinate Jacobi equation is the actual interior classical PDE -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_fd322ad1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckC2HolderJet_radial_hasDerivAt_interior {S : ℝ} {hS0 : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS0 α) {t : ℝ} (ht : t ∈ Ioo (-S) S) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (neckRadialExtension hS0 U.val.1 θ) (values U.val.2.1 (⟨t,ht.1.le,ht.2.le⟩,θ)) t :=
  (neckC2HolderJet_radial_hasDerivWithinAt U ⟨t,ht.1.le,ht.2.le⟩ θ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem neckC2HolderJet_radial_second_hasDerivAt_interior {S : ℝ} {hS0 : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS0 α) {t : ℝ} (ht : t ∈ Ioo (-S) S) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (deriv (neckRadialExtension hS0 U.val.1 θ))
      (values U.val.2.2.2.1 (⟨t,ht.1.le,ht.2.le⟩,θ)) t := by
  have hd := (neckC2HolderJet_radial_first_hasDerivWithinAt U ⟨t,ht.1.le,ht.2.le⟩ θ).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  rw [(neckC2HolderJet_radial_hasDerivAt_interior U hx θ).deriv]
  exact (intervalExtension_on_interval (show -S ≤ S by linarith)
    (neckSourceHeightSliceCLM S α θ U.val.2.1) ⟨x,hx.1.le,hx.2.le⟩).symm

theorem neckCompatibleJacobiSlice_lift {S : ℝ} {hS0 : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS0 α) {t : ℝ} (ht : t ∈ Ioo (-S) S) (θ : ℝ) :
    neckCompatibleJacobiSlice U ⟨t,ht.1.le,ht.2.le⟩ (θ : AddCircle (2 * Real.pi)) =
      cylinderJacobi (fun p : ℝ × ℝ => neckRadialExtension hS0 U.val.1 (p.2 : AddCircle (2 * Real.pi)) p.1) (t,θ) := by
  let p : Icc (-S) S := ⟨t,ht.1.le,ht.2.le⟩
  have hθ : (fun x : ℝ => neckRadialExtension hS0 U.val.1 (x : AddCircle (2 * Real.pi)) t) =
      (fun x : ℝ => values U.val.1 (p,(x : AddCircle (2 * Real.pi)))) := by
    funext x
    exact intervalExtension_on_interval _ (neckSourceHeightSliceCLM S α (x : AddCircle (2 * Real.pi)) U.val.1) p
  have hv : neckRadialExtension hS0 U.val.1 (θ : AddCircle (2 * Real.pi)) t =
      values U.val.1 (p,(θ : AddCircle (2 * Real.pi))) :=
    intervalExtension_on_interval _ (neckSourceHeightSliceCLM S α (θ : AddCircle (2 * Real.pi)) U.val.1) p
  unfold cylinderJacobi
  dsimp only
  rw [(neckC2HolderJet_radial_second_hasDerivAt_interior U ht (θ : AddCircle (2 * Real.pi))).deriv,
    hθ,neckC2HolderJet_second_angular_deriv U p θ,hv]
  rfl


end Steklov.Realization.Analytic.Neck
