module

public import SteklovLean.Realization.Analytic.NeckHigherBoundaryReconstruction
public import SteklovLean.Realization.Analytic.NeckNonconstantNormalTrace

@[expose] public section

/-! # Exact nonconstant boundary attainment of the combined height
The missing mean is stated explicitly; zero-mean data are attained pointwise.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_c1a74ff0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleC2_first_pair_add_high {α : ℝ≥0} (f : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    realCirclePair (2 * Real.pi) 1 (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1) θ +
      circleHighPart (2 * Real.pi) f.val.1 θ = f.val.1 θ - circleMean (2 * Real.pi) f.val.1 := by
  have hc := angularMoment_fourierCoeff (2 * Real.pi) f.val.1.continuous false 1
  have hs := angularMoment_fourierCoeff (2 * Real.pi) f.val.1.continuous true 1
  simp only [Bool.false_eq_true, ite_false, ite_true] at hc hs
  change (2 * angularMoment (2 * Real.pi) f.val.1 false 1) * circleCosine (2 * Real.pi) 1 θ +
    (2 * angularMoment (2 * Real.pi) f.val.1 true 1) * circleSine (2 * Real.pi) 1 θ + _ = _
  rw [hc, hs]
  unfold circleHighPart circleLowPart
  ring

theorem nonconstantDirichletHeight_endpoint (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    nonconstantDirichletHeight χ S f g (cylinderEndpoint (show 0 < S by linarith) right, θ) =
      (if right then g.val.1 θ - circleMean (2 * Real.pi) g.val.1
        else f.val.1 θ - circleMean (2 * Real.pi) f.val.1) := by
  have hfirst := firstAngularClassicalPair_endpoint χ hS
    (circleC2RealCoefficient f false 1) (circleC2RealCoefficient f true 1)
    (circleC2RealCoefficient g false 1) (circleC2RealCoefficient g true 1) right θ
  have hhigher := homogeneousHigherSumAll_endpoint_eq_high (show 0 < S by linarith) hα f g right θ
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hfirst hhigher ⊢ <;>
    change (firstDirichletClassicalField χ S f g).value _ + _ = _
  · change (firstAngularClassicalPair χ S _ _ _ _).value (-S, θ) + _ = _
    rw [hfirst, hhigher]
    exact circleC2_first_pair_add_high f θ
  · change (firstAngularClassicalPair χ S _ _ _ _).value (S, θ) + _ = _
    rw [hfirst, hhigher]
    exact circleC2_first_pair_add_high g θ

theorem nonconstantDirichletHeight_endpoint_of_zero_mean (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α)
    (hf : circleMean (2 * Real.pi) f.val.1 = 0) (hg : circleMean (2 * Real.pi) g.val.1 = 0)
    (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    nonconstantDirichletHeight χ S f g (cylinderEndpoint (show 0 < S by linarith) right, θ) =
      if right then g.val.1 θ else f.val.1 θ := by
  rw [nonconstantDirichletHeight_endpoint χ hS hα f g right θ, hf, hg, sub_zero, sub_zero]

end Steklov.Realization.Analytic.Neck
