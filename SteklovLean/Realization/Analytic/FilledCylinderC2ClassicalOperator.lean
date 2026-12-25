module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.NeckTestOperator

@[expose] public section

/-! Exact identification of the complete jet coordinates with ordinary
classical derivatives and the actual coordinate Jacobi operator. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set

section
variable {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)

def filledC2HolderJetLift (p : ℝ × ℝ) : ℝ :=
  values (U.val 0) (halfLineRetraction a p.1,(p.2 : AddCircle (2*Real.pi)))

theorem filledC2HolderJet_radial_second_interior {t : ℝ} (ht : a<t) (θ : AddCircle (2*Real.pi)) :
    deriv (deriv (fun s => values (U.val 0) (halfLineRetraction a s,θ))) t=
      values (U.val 3) (halfLineRetraction a t,θ) := by
  have he : halfLineRetraction a t=(⟨t,ht.le⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht.le)
  have hd := (filledC2HolderJet_radial_derivative U 1 ⟨t,ht.le⟩ θ).hasDerivAt (Ici_mem_nhds ht)
  have hd' : HasDerivAt (deriv (fun s => values (U.val 0) (halfLineRetraction a s,θ)))
      (values (U.val 3) (⟨t,ht.le⟩,θ)) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    have h := (filledC2HolderJet_radial_derivative U 0 ⟨s,hs.le⟩ θ).hasDerivAt (Ici_mem_nhds hs)
    have hr : halfLineRetraction a s=(⟨s,hs.le⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hs.le)
    simpa only [hr] using! h.deriv
  rw [he]
  exact hd'.deriv


theorem cylinderJacobi_filledC2HolderJetLift {t : ℝ} (ht : a<t) (x : ℝ) :
    cylinderJacobi (filledC2HolderJetLift U) (t,x)=
      values (U.val 3) (halfLineRetraction a t,(x : AddCircle (2*Real.pi)))+
      values (U.val 5) (halfLineRetraction a t,(x : AddCircle (2*Real.pi)))+
      2*neckPotential t*values (U.val 0) (halfLineRetraction a t,(x : AddCircle (2*Real.pi))) := by
  unfold cylinderJacobi filledC2HolderJetLift
  dsimp only
  rw [filledC2HolderJet_radial_second_interior U ht,
    filledC2HolderJet_angular_second U (halfLineRetraction a t) x]
end
end Steklov.Realization.Analytic
