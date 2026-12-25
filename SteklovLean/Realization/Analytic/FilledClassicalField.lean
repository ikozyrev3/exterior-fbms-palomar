module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet

@[expose] public section

/-! Ordinary classical fields on the closed cylinder. Only continuous
coordinate fields and genuine pure derivatives are data; no PDE,
bounded derivative norm or uniqueness conclusion is packaged. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Set

structure FilledClassicalField (a : ℝ) where
  value : C(FilledCylinder a,ℝ)
  radial : C(FilledCylinder a,ℝ)
  radial2 : C(FilledCylinder a,ℝ)
  angular : C(FilledCylinder a,ℝ)
  angular2 : C(FilledCylinder a,ℝ)
  radial_deriv : ∀ (t : Ici a) (θ : AddCircle (2*Real.pi)),
    HasDerivWithinAt (fun s => value (halfLineRetraction a s,θ)) (radial (t,θ)) (Ici a) t.val
  radial2_deriv : ∀ (t : Ici a) (θ : AddCircle (2*Real.pi)),
    HasDerivWithinAt (fun s => radial (halfLineRetraction a s,θ)) (radial2 (t,θ)) (Ici a) t.val
  angular_deriv : ∀ (t : Ici a) (x : ℝ),
    HasDerivAt (fun y : ℝ => value (t,(y : AddCircle (2*Real.pi)))) (angular (t,(x : AddCircle (2*Real.pi)))) x
  angular2_deriv : ∀ (t : Ici a) (x : ℝ),
    HasDerivAt (fun y : ℝ => angular (t,(y : AddCircle (2*Real.pi)))) (angular2 (t,(x : AddCircle (2*Real.pi)))) x

def filledClassicalFieldOfJet {a : ℝ} {α : NNReal} (U : FilledC2HolderJet a α) : FilledClassicalField a where
  value := ⟨values (U.val 0),(values (U.val 0)).continuous⟩
  radial := ⟨values (U.val 1),(values (U.val 1)).continuous⟩
  radial2 := ⟨values (U.val 3),(values (U.val 3)).continuous⟩
  angular := ⟨values (U.val 2),(values (U.val 2)).continuous⟩
  angular2 := ⟨values (U.val 5),(values (U.val 5)).continuous⟩
  radial_deriv t θ := filledC2HolderJet_radial_derivative U 0 t θ
  radial2_deriv t θ := filledC2HolderJet_radial_derivative U 1 t θ
  angular_deriv t x := filledC2HolderJet_angular_derivative U 0 t x
  angular2_deriv t x := filledC2HolderJet_angular_derivative U 2 t x

def filledClassicalFieldSub {a : ℝ} (F G : FilledClassicalField a) : FilledClassicalField a where
  value := F.value-G.value
  radial := F.radial-G.radial
  radial2 := F.radial2-G.radial2
  angular := F.angular-G.angular
  angular2 := F.angular2-G.angular2
  radial_deriv t θ := by simpa only using! (F.radial_deriv t θ).sub (G.radial_deriv t θ)
  radial2_deriv t θ := by simpa only using! (F.radial2_deriv t θ).sub (G.radial2_deriv t θ)
  angular_deriv t x := by simpa only using! (F.angular_deriv t x).sub (G.angular_deriv t x)
  angular2_deriv t x := by simpa only using! (F.angular2_deriv t x).sub (G.angular2_deriv t x)
end Steklov.Realization.Analytic
