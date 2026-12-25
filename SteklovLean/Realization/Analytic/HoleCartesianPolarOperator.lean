module

public import SteklovLean.Realization.Analytic.HoleFullCutoffResidual
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection
public import SteklovLean.Realization.Analytic.RealPolarLaplacian

@[expose] public section

/-! Exact quotient-circle polar reading of a Cartesian drift/potential
operator, with actual ordinary derivatives and explicit coefficient values. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4cd6109b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeCartesianPolarValue (u : (ℝ × ℝ) → ℝ) (r : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  u (r*circleCosine (2*Real.pi) 1 θ,r*circleSine (2*Real.pi) 1 θ)

theorem holeCartesianPolarValue_real (u : (ℝ × ℝ) → ℝ) (r θ : ℝ) :
    holeCartesianPolarValue u r (θ : AddCircle (2*Real.pi))=u (realPolarPoint r θ) := by
  unfold holeCartesianPolarValue realPolarPoint
  rw [circleFirstCosine_real,circleFirstSine_real]

theorem holeCartesianPolarOperator_eq {α : ℝ≥0} (br bθ V : Source (AddCircle (2*Real.pi)) α)
    {u : (ℝ × ℝ) → ℝ} {r θ b v : ℝ} (hr : r≠0)
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ))
    (hbr : values br (θ : AddCircle (2*Real.pi))=b*Real.cos θ)
    (hbθ : values bθ (θ : AddCircle (2*Real.pi))=-b*Real.sin θ)
    (hV : values V (θ : AddCircle (2*Real.pi))=v) :
    holePolarOperatorValue br bθ V (holeCartesianPolarValue u) r θ=
      realCartesianLaplacian u (realPolarPoint r θ)+
      b*deriv (fun x => u (x,(realPolarPoint r θ).2)) (realPolarPoint r θ).1+v*u (realPolarPoint r θ) := by
  unfold holePolarOperatorValue
  simp_rw [holeCartesianPolarValue_real]
  rw [hbr,hbθ,hV]
  exact (realCartesian_drift_potential_eq_polar hr hu b v).symm

end Steklov.Realization.Analytic
