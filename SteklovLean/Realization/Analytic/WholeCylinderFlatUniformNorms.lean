module

public import SteklovLean.Realization.Analytic.WholeCylinderFlatRobinData

@[expose] public section

/-! Uniform actual flat-circle and C1,alpha Robin-data bounds in the
original whole-cylinder source norm, independent of the radial circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_ab771b06_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def wholeCylinderFlatCircleNormConstant (α : ℝ≥0) (first : Bool) : ℝ :=
  if first then 4*Real.pi^(α : ℝ)*(∑' k : ℕ, 1/((k+1 : ℕ) : ℝ)^(1+(α : ℝ)))
  else 4*(∑' k : ℕ, 1/((k+1 : ℕ) : ℝ)^2)

theorem wholeCylinderFlatCircleNormConstant_nonneg (α : ℝ≥0) (first : Bool) :
    0≤wholeCylinderFlatCircleNormConstant α first := by
  cases first <;> unfold wholeCylinderFlatCircleNormConstant <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> positivity

theorem tsum_wholeCylinderFlatMajorant {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (first : Bool) :
    (∑' k, wholeCylinderFlatMajorant q first k)=wholeCylinderFlatCircleNormConstant α first*‖q‖ := by
  cases first <;> unfold wholeCylinderFlatMajorant wholeCylinderFlatCircleNormConstant <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,tsum_mul_left] <;> ring

theorem norm_wholeCylinderFlatCircle_le {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) (first : Bool) (t : ℝ) :
    ‖wholeCylinderFlatCircle q first t‖≤wholeCylinderFlatCircleNormConstant α first*‖q‖ := by
  have h := tsum_of_norm_bounded (summable_wholeCylinderFlatMajorant hα q first).hasSum
    (fun k => norm_wholeCylinderFlatTerm_le q first k t)
  change ‖wholeCylinderFlatCircle q first t‖≤_ at h
  exact h.trans_eq (tsum_wholeCylinderFlatMajorant q first)

def wholeCylinderFlatAngularNormConstant (α : ℝ≥0) : ℝ := 4*Real.pi*(1+globalPoissonDefectBound α)

theorem norm_wholeCylinderFlatAngularHessian_le {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) (t : ℝ) :
    ‖wholeCylinderFlatAngularHessian q t‖≤(1+globalPoissonDefectBound α)*‖q‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add (norm_globalSourceAngularSlice_le q t)
    (norm_globalSymmetricPoissonDefect_le hα q t)).trans_eq (by ring))

theorem norm_wholeCylinderFlatAngularCircle_le {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t : ℝ) :
    ‖wholeCylinderFlatAngularCircle hα q hq t‖≤wholeCylinderFlatAngularNormConstant α*‖q‖ := by
  apply (norm_zeroMeanCirclePrimitive_le _ _).trans
  exact (mul_le_mul_of_nonneg_left (norm_wholeCylinderFlatAngularHessian_le hα q t)
    (by positivity : 0≤4*Real.pi)).trans_eq (by unfold wholeCylinderFlatAngularNormConstant; ring)

def wholeCylinderFlatRobinUniformConstant (α : ℝ≥0) : ℝ :=
  max
    (max (wholeCylinderFlatCircleNormConstant α true) (Real.pi^(1-(α : ℝ))*globalPoissonDefectBound α)+
      max (wholeCylinderFlatCircleNormConstant α false) (Real.pi^(1-(α : ℝ))*wholeCylinderFlatAngularNormConstant α))
    (max (globalPoissonDefectBound α) (globalPoissonMixedAngularHolderConstant α)+
      max (wholeCylinderFlatAngularNormConstant α) (Real.pi^(1-(α : ℝ))*(1+globalPoissonDefectBound α)))

theorem wholeCylinderFlatRobinUniformConstant_nonneg (α : ℝ≥0) :
    0≤wholeCylinderFlatRobinUniformConstant α := by
  exact (add_nonneg
    ((wholeCylinderFlatCircleNormConstant_nonneg α true).trans (le_max_left _ _))
    ((wholeCylinderFlatCircleNormConstant_nonneg α false).trans (le_max_left _ _))).trans (le_max_left _ _)

theorem norm_wholeCylinderFlatRobinData_uniform_le {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source GlobalAngularCylinder α) (hq : ∀ t, globalSourceMomentBounded q false 0 t=0)
    {c : ℝ} (hc : |c|≤1) (t : ℝ) :
    ‖wholeCylinderFlatRobinData hα hα1 q hq c t‖≤wholeCylinderFlatRobinUniformConstant α*‖q‖ := by
  have hP : 0≤Real.pi^(1-(α : ℝ)) := by positivity
  have hR := max_le_max (norm_wholeCylinderFlatCircle_le hα q true t)
    (mul_le_mul_of_nonneg_left (norm_globalPoissonMixedDefectBochner_le hα q t) hP)
  have hF := max_le_max (norm_wholeCylinderFlatCircle_le hα q false t)
    (mul_le_mul_of_nonneg_left (norm_wholeCylinderFlatAngularCircle_le hα q hq t) hP)
  have hA := max_le_max (norm_wholeCylinderFlatAngularCircle_le hα q hq t)
    (mul_le_mul_of_nonneg_left (norm_wholeCylinderFlatAngularHessian_le hα q t) hP)
  simp only [← mul_assoc,← max_mul_of_nonneg _ _ (norm_nonneg q)] at hR hF hA
  have hcF := mul_le_of_le_one_left
    (show 0≤max ‖wholeCylinderFlatCircle q false t‖
      (Real.pi^(1-(α : ℝ))*‖wholeCylinderFlatAngularCircle hα q hq t‖) by positivity) hc
  have hcA := mul_le_of_le_one_left
    (show 0≤max ‖wholeCylinderFlatAngularCircle hα q hq t‖
      (Real.pi^(1-(α : ℝ))*‖wholeCylinderFlatAngularHessian q t‖) by positivity) hc
  apply (norm_wholeCylinderFlatRobinData_le hα hα1 q hq c t).trans
  apply (max_le_max (add_le_add hR (hcF.trans hF)) (add_le_add le_rfl (hcA.trans hA))).trans_eq
  unfold wholeCylinderFlatRobinUniformConstant
  rw [← add_mul,← add_mul,← max_mul_of_nonneg _ _ (norm_nonneg q)]

end Steklov.Realization.Analytic
