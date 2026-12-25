module

public import SteklovLean.Realization.Analytic.MixedReflection
public import SteklovLean.Realization.Analytic.NeckActualOperator
public import SteklovLean.Realization.Analytic.NeckSolutionOperator

@[expose] public section

/-! **The reflection `φ ↦ -φ` on one full bridge, pointwise**: the jet of the reflected height (`heightJet_fullHeightTo`), its two gauges (`fullGauge_fullHeightTo`) and the force profile, whose coefficients become `(z₁, -z₂)` (`fullCore_reflect`).
These are the data of a full bridge in the projected equation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_2e1fe080_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- **The jet of a reflected height of a full neck**: the derivatives of odd order in `φ` change the sign. -/
theorem heightJet_fullHeightTo {S S' : ℝ} (h : S' = S) (hS' : 0 ≤ S') (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS' α) (m : Fin 6) (p : Pl) :
    heightJet hS (fullHeightTo h hS' hS α U) m p = (![1, 1, -1, 1, -1, 1] : Fin 6 → ℝ) m * heightJet hS' U m (sheetReflect 0 p) := by
  subst h
  have e : ((sheetReflect 0 p).2 : AddCircle (2 * Real.pi)) = -(p.2 : AddCircle (2 * Real.pi)) := by
    change ((0 - p.2 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [zero_sub, AddCircle.coe_neg]
  unfold heightJet
  rw [e]
  fin_cases m
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (one_mul _).symm

/-- The gauges of a reflected height of a full neck. -/
theorem fullGauge_fullHeightTo {S S' : ℝ} (h : S' = S) (hS' : 0 < S') (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS'.le α) :
    fullGaugeCLM hS (fullHeightTo h hS'.le hS.le α U) = coefficientReflect (fullGaugeCLM hS' U) := by
  subst h
  exact Prod.ext (fullNeckGauge_axisReflection hS U false) (fullNeckGauge_axisReflection hS U true)

/-- The force profile with the coefficients `(z₁, -z₂)` is the reflected force profile. -/
theorem fullCore_reflect (χ : ForceProfileCutoff) {S S' : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (z : ℝ × ℝ) {p : AngularCylinder S} {p' : AngularCylinder S'} (e1 : p'.1.1 = p.1.1) (e2 : p'.2 = -p.2) :
    values (articleBrokenFullCoreProfileCLM (S := S') χ α hα1 z) p' = values (articleBrokenFullCoreProfileCLM (S := S) χ α hα1 (coefficientReflect z)) p := by
  rw [articleBrokenFullCoreProfileCLM_values, articleBrokenFullCoreProfileCLM_values, e1, e2]
  refine congrArg _ ?_
  change z.1 * circleCosine (2 * Real.pi) 1 (-p.2) + z.2 * circleSine (2 * Real.pi) 1 (-p.2) = z.1 * circleCosine (2 * Real.pi) 1 p.2 + -z.2 * circleSine (2 * Real.pi) 1 p.2
  rw [circleCosine_neg_angle, circleSine_neg_angle]
  ring


end Steklov.Realization.Analytic
