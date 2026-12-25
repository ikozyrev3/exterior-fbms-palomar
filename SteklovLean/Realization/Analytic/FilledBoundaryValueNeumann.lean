module

public import SteklovLean.Realization.Analytic.FilledBoundaryCircleJets
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! A true closed-end Neumann jet has a Neumann-compatible half-circle
value trace. Both angular endpoints are retained. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d8e9acdb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d k R : ℝ} {α : ℝ≥0} (hk : 0<k) (hklo : 1/2≤k)
    (hR : 0≤R) (hR1 : R≤1) (θ0 : ℝ) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (U : FilledC2HolderJet (filledDoublingA d) α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)

theorem filledBoundaryCircleValueJet_first_restrict (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    (filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 U hB).val.2.1 θ=
      (R/k)*(-circleSine (2*Real.pi) 1 θ*
        filledUnitCoordinateLift U 0 1 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R)+
        circleCosine (2*Real.pi) 1 θ*
        filledUnitCoordinateLift U 0 2 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R)) := by
  change values (filledPhysicalCircleFirstTrace hk hR (filledDoublingA d+3,θ0) hα1
    (filledBoundaryCirclePatch d k θ0) _ _ (filledShiftedNeumannJet hα U hB 3)) θ=_
  rw [filledPhysicalCircleFirstTrace_values,
    filledBoundaryCircleCoordinateTrace_restrict hk hklo hR hR1 θ0 hα U hB 1 1 θ hcos,
    filledBoundaryCircleCoordinateTrace_restrict hk hklo hR hR1 θ0 hα U hB 1 2 θ hcos]
  simp only [pow_one,filledUnitCoordinateLift,zero_add]
  ring

theorem filledBoundaryCircleValueJet_endpoint_first_zero (right : Bool) :
    (filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 U hB).val.2.1
      ((halfAngleEndpoint right).val : AddCircle (2*Real.pi))=0 := by
  let θ : AddCircle (2*Real.pi) := ((halfAngleEndpoint right).val : AddCircle (2*Real.pi))
  have hc : circleCosine (2*Real.pi) 1 θ=0 := by
    rw [circleFirstCosine_real]
    cases right <;> simp [θ,halfAngleEndpoint]
  have hp : (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R).1=filledDoublingA d := by
    change filledDoublingA d+R*1*circleCosine (2*Real.pi) 1 θ/k=filledDoublingA d
    rw [hc]
    simp
  have hu : filledUnitCoordinateLift U 0 1 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R)=0 := by
    unfold filledUnitCoordinateLift
    rw [hp]
    have hr : halfLineRetraction (filledDoublingA d) (filledDoublingA d)=
        (⟨filledDoublingA d,by change filledDoublingA d≤filledDoublingA d; exact le_rfl⟩ : Ici (filledDoublingA d)) := Subtype.ext (halfLineRetraction_eq le_rfl)
    rw [hr]
    simpa only [filledJetRobinValue,zero_mul,sub_zero,zero_add] using
      hB (((filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R).2 : ℝ) : AddCircle (2*Real.pi))
  rw [filledBoundaryCircleValueJet_first_restrict hk hklo hR hR1 θ0 hα hα1 U hB θ hc.ge,hu,hc]
  simp

theorem filledBoundaryHalfValue_mem_neumann :
    halfCircleC2RestrictionCLM α (filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 U hB)∈
      halfNeumannC2Submodule α :=
  halfCircleC2Restriction_mem_neumann _
    (filledBoundaryCircleValueJet_endpoint_first_zero hk hklo hR hR1 θ0 hα hα1 U hB)

end
end Steklov.Realization.Analytic
