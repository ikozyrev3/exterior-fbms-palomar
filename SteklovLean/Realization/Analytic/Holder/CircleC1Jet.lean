module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Series
public import SteklovLean.Realization.Analytic.Holder.CircleIntegral

@[expose] public section

/-! # The complete compatible C¹,α space on the actual circle
Closed integral defects define the space; classical derivative compatibility
and its converse are proved using actual lifted integrals.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

def circleC1DefectCLM (α : ℝ≥0) (t : ℝ) :
    (Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α) →L[ℝ] ℝ :=
  circleHolderPairEvalCLM α false (t : AddCircle (2 * Real.pi)) - circleHolderPairEvalCLM α false 0 -
    (circleLiftIntegralCLM t).comp ((sourceToContinuousCLM α).comp (ContinuousLinearMap.snd ℝ _ _))

def circleC1JetSubmodule (α : ℝ≥0) :
    Submodule ℝ (Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α) :=
  ⨅ t : ℝ, (circleC1DefectCLM α t).ker

theorem mem_circleC1JetSubmodule_iff_integral {α : ℝ≥0}
    (f : Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α) :
    f ∈ circleC1JetSubmodule α ↔ ∀ t : ℝ,
      values f.1 (t : AddCircle (2 * Real.pi)) - values f.1 0 =
        circleLiftIntegralCLM t (sourceToContinuousCLM α f.2) := by
  simp only [circleC1JetSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ t : ℝ, values f.1 (t : AddCircle (2 * Real.pi)) - values f.1 0 -
    circleLiftIntegralCLM t (sourceToContinuousCLM α f.2) = 0) ↔ _
  simp only [sub_eq_zero]

theorem mem_circleC1JetSubmodule_iff_derivative {α : ℝ≥0}
    (f : Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α) :
    f ∈ circleC1JetSubmodule α ↔ ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => values f.1 (x : AddCircle (2 * Real.pi)))
        (values f.2 (t : AddCircle (2 * Real.pi))) t := by
  rw [mem_circleC1JetSubmodule_iff_integral]
  constructor
  · exact fun h => hasDerivAt_circle_of_integral (sourceToContinuousCLM α f.1) (sourceToContinuousCLM α f.2) h
  · exact fun h t => circle_integral_of_hasDerivAt (sourceToContinuousCLM α f.1) (sourceToContinuousCLM α f.2) h t

theorem isClosed_circleC1JetSubmodule (α : ℝ≥0) : IsClosed (circleC1JetSubmodule α :
    Set (Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α)) := by
  simp only [circleC1JetSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun t => (circleC1DefectCLM α t).isClosed_ker

abbrev CircleC1Jet (α : ℝ≥0) := circleC1JetSubmodule α

instance circleC1JetNormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (CircleC1Jet α) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ)
    (E := Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α) (circleC1JetSubmodule α)

instance circleC1JetNormedSpace (α : ℝ≥0) : NormedSpace ℝ (CircleC1Jet α) :=
  Submodule.normedSpace (𝕜 := ℝ)
    (E := Source (AddCircle (2 * Real.pi)) α × Source (AddCircle (2 * Real.pi)) α) (circleC1JetSubmodule α)

instance circleC1JetCompleteSpace (α : ℝ≥0) : CompleteSpace (CircleC1Jet α) :=
  (isClosed_circleC1JetSubmodule α).completeSpace_coe

theorem circleC1Jet_hasDerivAt {α : ℝ≥0} (f : CircleC1Jet α) (t : ℝ) :
    HasDerivAt (fun x : ℝ => values f.val.1 (x : AddCircle (2 * Real.pi)))
      (values f.val.2 (t : AddCircle (2 * Real.pi))) t :=
  (mem_circleC1JetSubmodule_iff_derivative f.val).mp f.property t

theorem norm_circleC1Jet_eq {α : ℝ≥0} (f : CircleC1Jet α) :
    ‖f‖ = max ‖f.val.1‖ ‖f.val.2‖ := rfl

end Steklov.Realization.Analytic.Holder
