module

public import SteklovLean.Realization.Analytic.NeckC2HolderJet

@[expose] public section

/-! # Genuine closed radial and angular derivatives of every compatible neck jet -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_edd9220a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckC2HolderJet_radial_hasDerivWithinAt {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (neckRadialExtension hS U.val.1 θ) (values U.val.2.1 (t,θ)) (Icc (-S) S) t.val :=
  neckRadialCompatible_hasDerivWithinAt hS _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).1 t θ

theorem neckC2HolderJet_radial_first_hasDerivWithinAt {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (neckRadialExtension hS U.val.2.1 θ) (values U.val.2.2.2.1 (t,θ)) (Icc (-S) S) t.val :=
  neckRadialCompatible_hasDerivWithinAt hS _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).2.1 t θ

theorem neckC2HolderJet_angular_first_radial_hasDerivWithinAt {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (neckRadialExtension hS U.val.2.2.1 θ) (values U.val.2.2.2.2.1 (t,θ)) (Icc (-S) S) t.val :=
  neckRadialCompatible_hasDerivWithinAt hS _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).2.2.1 t θ

theorem neckC2HolderJet_angular_hasDerivAt {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => values U.val.1 (t,(x : AddCircle (2 * Real.pi))))
      (values U.val.2.2.1 (t,(θ : AddCircle (2 * Real.pi)))) θ :=
  neckAngularCompatible_hasDerivAt S _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).2.2.2.1 t θ

theorem neckC2HolderJet_radial_first_angular_hasDerivAt {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => values U.val.2.1 (t,(x : AddCircle (2 * Real.pi))))
      (values U.val.2.2.2.2.1 (t,(θ : AddCircle (2 * Real.pi)))) θ :=
  neckAngularCompatible_hasDerivAt S _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).2.2.2.2.1 t θ

theorem neckC2HolderJet_angular_first_angular_hasDerivAt {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => values U.val.2.2.1 (t,(x : AddCircle (2 * Real.pi))))
      (values U.val.2.2.2.2.2 (t,(θ : AddCircle (2 * Real.pi)))) θ :=
  neckAngularCompatible_hasDerivAt S _ _ ((mem_neckC2JetSubmodule_iff hS U.val).mp U.property).2.2.2.2.2 t θ

theorem neckC2HolderJet_radial_derivWithin {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (U : NeckC2HolderJet hS.le α) (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    derivWithin (neckRadialExtension hS.le U.val.1 θ) (Icc (-S) S) t.val = values U.val.2.1 (t,θ) :=
  (neckC2HolderJet_radial_hasDerivWithinAt U t θ).derivWithin (uniqueDiffOn_Icc (by linarith) t.val t.property)


theorem neckC2HolderJet_second_angular_deriv {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (θ : ℝ) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => values U.val.1 (t,(y : AddCircle (2 * Real.pi)))) x) θ =
      values U.val.2.2.2.2.2 (t,(θ : AddCircle (2 * Real.pi))) := by
  have he : (fun x : ℝ => deriv (fun y : ℝ => values U.val.1 (t,(y : AddCircle (2 * Real.pi)))) x) =
      (fun x : ℝ => values U.val.2.2.1 (t,(x : AddCircle (2 * Real.pi)))) := by
    funext x
    exact (neckC2HolderJet_angular_hasDerivAt U t x).deriv
  rw [he]
  exact (neckC2HolderJet_angular_first_angular_hasDerivAt U t θ).deriv


end Steklov.Realization.Analytic.Neck
