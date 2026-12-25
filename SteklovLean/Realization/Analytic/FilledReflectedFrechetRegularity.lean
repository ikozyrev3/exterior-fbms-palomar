module

public import SteklovLean.Realization.Analytic.FilledReflectedDerivativeCompatibility
public import SteklovLean.Realization.Analytic.NeckContinuousPartials

@[expose] public section

/-! Joint, genuine C2 regularity of the reflected Neumann height on every
real angular lift, including the former boundary line. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

section
variable {a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (θ : ℝ)

def filledReflectedCoordinateLift (i : Fin 6) (p : ℝ × ℝ) : ℝ :=
  values (filledNeumannReflectedCoordinates hα U hB i)
    (p.1,((θ+p.2 : ℝ) : AddCircle (2*Real.pi)))

theorem continuous_filledReflectedCoordinateLift (i : Fin 6) :
    Continuous (filledReflectedCoordinateLift hα U hB θ i) := by
  apply (values (filledNeumannReflectedCoordinates hα U hB i)).continuous.comp
  fun_prop

theorem filledReflectedCoordinateLift_radial (i : Fin 3) (p : ℝ × ℝ) :
    HasDerivAt (fun s => filledReflectedCoordinateLift hα U hB θ
      (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1 (s,p.2))
      (filledReflectedCoordinateLift hα U hB θ (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 p) p.1 :=
  filledNeumannReflectedCoordinates_radial_derivative hα U hB i
    ((θ+p.2 : ℝ) : AddCircle (2*Real.pi)) p.1

theorem filledReflectedCoordinateLift_angular (i : Fin 3) (p : ℝ × ℝ) :
    HasDerivAt (fun y => filledReflectedCoordinateLift hα U hB θ
      (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1 (p.1,y))
      (filledReflectedCoordinateLift hα U hB θ (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2 p) p.2 := by
  have hd := (filledNeumannReflectedCoordinates_angular_derivative hα U hB i p.1 (θ+p.2)).comp p.2
    ((hasDerivAt_id p.2).const_add θ)
  simpa only [filledReflectedCoordinateLift,Function.comp_def,mul_one,add_comm θ] using! hd


theorem hasFDerivAt_filledReflectedHeight (p : ℝ × ℝ) :
    HasFDerivAt (filledReflectedCoordinateLift hα U hB θ 0)
      (realCoordinateDifferential (filledReflectedCoordinateLift hα U hB θ 1 p)
        (filledReflectedCoordinateLift hα U hB θ 2 p)) p := by
  exact (hasStrictFDerivAt_of_continuous_coordinate_partials isOpen_univ
    (continuous_filledReflectedCoordinateLift hα U hB θ 1).continuousOn
    (continuous_filledReflectedCoordinateLift hα U hB θ 2).continuousOn
    (fun q _ => filledReflectedCoordinateLift_radial hα U hB θ 0 q)
    (fun q _ => filledReflectedCoordinateLift_angular hα U hB θ 0 q) (mem_univ p)).hasFDerivAt


end
end Steklov.Realization.Analytic
