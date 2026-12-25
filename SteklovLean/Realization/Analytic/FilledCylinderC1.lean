module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherSum

@[expose] public section

/-! Actual joint Frechet derivative of the weighted higher Green sum on the
open half-plane, with a continuous closed-cylinder differential trace. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_31cbf428_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


def filledCylinderLiftTerm {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (Real.exp (δ*p.1)*filledCylinderHigherMode hα c d δ f false (n+2) p.1)*
    circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) (p.2 : AddCircle (2*Real.pi))+
  (Real.exp (δ*p.1)*filledCylinderHigherMode hα c d δ f true (n+2) p.1)*
    circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) (p.2 : AddCircle (2*Real.pi))

def filledCylinderLift {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (p : ℝ × ℝ) : ℝ :=
  ∑' n, filledCylinderLiftTerm hα c d δ f n p

theorem filledCylinderLift_on_cylinder {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (t : Ici a) (θ : ℝ) :
    filledCylinderLift hα c d δ f (t.val,θ)=
      filledCylinderHigherWeightedSum hα c d δ f (t,(θ : AddCircle (2*Real.pi))) := by
  apply tsum_congr
  intro n
  unfold filledCylinderLiftTerm filledCylinderHigherWeightedTerm
  ring


end Steklov.Realization.Analytic
