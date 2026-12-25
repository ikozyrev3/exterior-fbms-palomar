module

public import SteklovLean.Realization.Analytic.FilledCylinderC1
public import SteklovLean.Realization.Analytic.FilledCylinderLowModes

@[expose] public section

/-! Actual joint C1 regularity of the full zero/first/higher Green candidate
on the open coordinate half-plane. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_a7622815_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


def filledCylinderCandidateLift {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (p : ℝ × ℝ) : ℝ :=
  filledCylinderZeroMode hα c d δ f p.1+
    filledCylinderFirstMode hα c δ f false p.1*circleCosine (2*Real.pi) 1 (p.2 : AddCircle (2*Real.pi))+
    filledCylinderFirstMode hα c δ f true p.1*circleSine (2*Real.pi) 1 (p.2 : AddCircle (2*Real.pi))+
    Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p

theorem filledCylinderCandidateLift_on_cylinder {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (t : Ici a) (θ : ℝ) :
    filledCylinderCandidateLift hα c d δ f (t.val,θ)=
      filledCylinderCandidate hα c d δ f (t,(θ : AddCircle (2*Real.pi))) := by
  unfold filledCylinderCandidateLift filledCylinderCandidate
  rw [filledCylinderLift_on_cylinder hα f t θ]


end Steklov.Realization.Analytic
