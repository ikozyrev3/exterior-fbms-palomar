module

public import SteklovLean.Realization.Analytic.WholeCylinderFlatSeries

@[expose] public section

/-! Exact removal of a genuinely vanishing first harmonic from the whole-line
flat sum, with all evaluations made explicit before shifting the sum. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_f567d041_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem wholeCylinderFlatTerm_zero_of_first_moments {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (hz : ∀ sine : Bool, globalSourceMomentBounded q sine 1=0) (t : ℝ) :
    wholeCylinderFlatTerm q false 0 t=0 := by
  ext θ
  simp only [wholeCylinderFlatTerm,wholeCylinderFlatAmplitude,ContinuousMap.coe_mk,
    ContinuousMap.zero_apply,Nat.zero_add,Nat.cast_one,Bool.false_eq_true,ite_false]
  rw [hz false,hz true]
  simp [wholeLineFlatGreen,expRightTail,expLeftTail]

theorem wholeCylinderFlatCircle_eq_shifted {α : ℝ≥0} (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (hz : ∀ sine : Bool, globalSourceMomentBounded q sine 1=0) (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    wholeCylinderFlatCircle q false t θ=
      ∑' k : ℕ, ((2*wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (globalSourceMomentBounded q false ((k+2 : ℕ) : ℤ)) t)*
        circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) θ+
        (2*wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (globalSourceMomentBounded q true ((k+2 : ℕ) : ℤ)) t)*
          circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) θ) := by
  have hs := (ContinuousMap.evalCLM ℝ θ).hasSum (hasSum_wholeCylinderFlatTerm hα q false t)
  change HasSum (fun k => wholeCylinderFlatTerm q false k t θ) (wholeCylinderFlatCircle q false t θ) at hs
  have h0 : wholeCylinderFlatTerm q false 0 t θ=0 := by
    rw [wholeCylinderFlatTerm_zero_of_first_moments q hz t]
    rfl
  have he := hs.tsum_eq.symm
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs.summable),h0,zero_add] at he
  simpa only [wholeCylinderFlatTerm,wholeCylinderFlatAmplitude,ContinuousMap.coe_mk,
    Bool.false_eq_true,ite_false,Nat.add_assoc,show (1 : ℕ)+1=2 by norm_num] using he

end Steklov.Realization.Analytic
