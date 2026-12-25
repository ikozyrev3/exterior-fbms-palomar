module

public import SteklovLean.MazetMendesParametrization

@[expose] public section

noncomputable section
open scoped ContDiff
namespace SteklovLean.MazetMendesSecondDerivatives
open MazetMendesProfiles MazetMendesParametrization

def secondCoordinates (α t θ : ℝ) : Fin 3 → ℝ :=
  ![radius α t * Real.cos θ, radius α t * Real.sin θ, 0]
def secondVector (α t θ : ℝ) : Ambient := WithLp.toLp 2 (secondCoordinates α t θ)

theorem time_second (α t θ : ℝ) :
    HasDerivAt (fun u ↦ timeVector α u θ) (secondVector α t θ) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (velocity_derivative α t).mul_const _
  · exact (velocity_derivative α t).mul_const _
  · exact hasDerivAt_const t _

theorem angle_second (α t θ : ℝ) :
    HasDerivAt (fun u ↦ angleVector α t u) (-secondVector α t θ) θ := by
  have h : HasDerivAt (fun u ↦ angleCoordinates α t u) (-secondCoordinates α t θ) θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert (Real.hasDerivAt_sin θ).const_mul (-radius α t) using 1 <;>
        first | rfl | simp [secondCoordinates]
    · convert (Real.hasDerivAt_cos θ).const_mul (radius α t) using 1 <;>
        first | rfl | simp [secondCoordinates]
    · convert hasDerivAt_const θ (0 : ℝ) using 1 <;> first | rfl | simp [secondCoordinates]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h


theorem smooth_position (α : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ position α p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ coordinates α p.1 p.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [coordinates,radius,height] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp h

end SteklovLean.MazetMendesSecondDerivatives


