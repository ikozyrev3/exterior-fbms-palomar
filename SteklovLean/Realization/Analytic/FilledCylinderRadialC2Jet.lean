module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet

@[expose] public section

/-! An exact adapter for angle-independent scalar modes.  Compatibility is
proved from ordinary within derivatives; no C2 regularity is assumed. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Set

section
variable {a : ℝ} {α : NNReal}
    (V R RR : FilledCylinderSource a α)
    (v r rr : ℝ → ℝ)
    (hv : ∀ p, values V p=v p.1.val)
    (hr : ∀ p, values R p=r p.1.val)
    (hrr : ∀ p, values RR p=rr p.1.val)
    (dv : ∀ t, a≤t → HasDerivWithinAt v (r t) (Ici a) t)
    (dr : ∀ t, a≤t → HasDerivWithinAt r (rr t) (Ici a) t)

def filledCylinderRadialC2Coordinates : FilledC2HolderAmbient a α :=
  ![V,R,0,RR,0,0]

theorem radial_compatible (F G : FilledCylinderSource a α)
    (f g : ℝ → ℝ) (hf : ∀ p, values F p=f p.1.val)
    (hg : ∀ p, values G p=g p.1.val)
    (hd : ∀ t, a≤t → HasDerivWithinAt f (g t) (Ici a) t) :
    (F,G)∈filledRadialCompatibleSubmodule a α := by
  apply filledRadialCompatible_of_hasDerivWithinAt
  intro t ht θ
  simp only [hg]
  apply (hd t ht).congr
  · intro s hs
    rw [hf,halfLineRetraction_eq hs]
  · rw [hf,halfLineRetraction_eq ht]

theorem angular_compatible_zero (F : FilledCylinderSource a α)
    (f : ℝ → ℝ) (hf : ∀ p, values F p=f p.1.val) :
    (F,0)∈filledAngularCompatibleSubmodule a α := by
  apply filledAngularCompatible_of_hasDerivAt
  intro t x
  simp only [hf]
  change HasDerivAt (fun _ : ℝ => f t.val) 0 x
  exact hasDerivAt_const x (f t.val)

def filledCylinderRadialC2Jet : FilledC2HolderJet a α := by
  refine ⟨filledCylinderRadialC2Coordinates V R RR,?_⟩
  apply (mem_filledC2JetSubmodule_iff _).mpr
  change (V,R)∈_ ∧ (R,RR)∈_ ∧ (0,0)∈_ ∧ (V,0)∈_ ∧ (R,0)∈_ ∧ (0,0)∈_
  exact ⟨radial_compatible V R v r hv hr dv,
    radial_compatible R RR r rr hr hrr dr, (filledRadialCompatibleSubmodule a α).zero_mem,
    angular_compatible_zero V v hv, angular_compatible_zero R r hr,
    (filledAngularCompatibleSubmodule a α).zero_mem⟩


theorem norm_filledCylinderRadialC2Jet_le {C : ℝ} (hC : 0≤C)
    (hV : ‖V‖≤C) (hR : ‖R‖≤C) (hRR : ‖RR‖≤C) :
    ‖filledCylinderRadialC2Jet V R RR v r rr hv hr hrr dv dr‖≤C := by
  apply norm_filledC2HolderJet_le _ hC
  intro i
  fin_cases i
  · exact hV
  · exact hR
  · simpa [filledCylinderRadialC2Jet,filledCylinderRadialC2Coordinates] using hC
  · exact hRR
  · simpa [filledCylinderRadialC2Jet,filledCylinderRadialC2Coordinates] using hC
  · simpa [filledCylinderRadialC2Jet,filledCylinderRadialC2Coordinates] using hC
end
end Steklov.Realization.Analytic
