module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalEndConvex
public import SteklovLean.Realization.Analytic.Holder.ClosedCylinderDerivativeLift
public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback
public import SteklovLean.Realization.Analytic.HolePolarChord

@[expose] public section

/-! Actual Holder traces on a complete physical cut circle. The whole
circle/end/patch inclusion hypotheses are explicit; no half-cut is inferred. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d6bc1ba8_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem lipschitz_holePolarPoint_cut {R : ℝ} (hR : 0≤R) :
    LipschitzWith ⟨2*R,by positivity⟩ (holePolarPoint R 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  change dist (holePolarPoint R 1 θ) (holePolarPoint R 1 φ)≤(2*R)*dist θ φ
  have hc := circle_lipschitz_of_derivative_bound (circleCosine (2*Real.pi) 1)
    (fun θ => -circleSine (2*Real.pi) 1 θ)
    (fun x => by simpa only [circleFirstCosine_real,circleFirstSine_real] using Real.hasDerivAt_cos x)
    (fun θ => by simpa only [abs_neg] using abs_circleSine_le_one (2*Real.pi) 1 θ) θ φ
  have hs := circle_lipschitz_of_derivative_bound (circleSine (2*Real.pi) 1)
    (circleCosine (2*Real.pi) 1)
    (fun x => by simpa only [circleFirstCosine_real,circleFirstSine_real] using Real.hasDerivAt_sin x)
    (fun θ => abs_circleCosine_le_one (2*Real.pi) 1 θ) θ φ
  simp only [one_mul] at hc hs
  have hn := Complex.norm_le_abs_re_add_abs_im (holePolarPoint R 1 θ-holePolarPoint R 1 φ)
  rw [← dist_eq_norm] at hn
  simp only [holePolarPoint,Complex.sub_re,Complex.sub_im,mul_one] at hn
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hR] at hn
  calc
    dist (holePolarPoint R 1 θ) (holePolarPoint R 1 φ) ≤ R*|circleCosine (2*Real.pi) 1 θ-circleCosine (2*Real.pi) 1 φ|+
        R*|circleSine (2*Real.pi) 1 θ-circleSine (2*Real.pi) 1 φ| := by simpa only [holePolarPoint,mul_one] using hn
    _ ≤ R*dist θ φ+R*dist θ φ := add_le_add (mul_le_mul_of_nonneg_left hc hR)
      (mul_le_mul_of_nonneg_left hs hR)
    _ = (2*R)*dist θ φ := by ring

section
variable {d k R : ℝ} (hR : 0≤R) (base : ℝ×ℝ)
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)

def holePhysicalCircleInclusion (θ : AddCircle (2*Real.pi)) : Z :=
  ⟨⟨holePolarPoint R 1 θ,hcircle θ⟩,hZ θ⟩

theorem lipschitz_holePhysicalCircleInclusion :
    LipschitzWith ⟨2*R,by positivity⟩ (holePhysicalCircleInclusion base Z hcircle hZ) := by
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  exact (lipschitz_holePolarPoint_cut hR).dist_le_mul θ φ

def holePhysicalCircleTraceCLM (α : ℝ≥0) : Source Z α →L[ℝ] Source (AddCircle (2*Real.pi)) α :=
  lipschitzSourcePullbackCLM α ⟨2*R,by positivity⟩
    ⟨holePhysicalCircleInclusion base Z hcircle hZ,(lipschitz_holePhysicalCircleInclusion hR base Z hcircle hZ).continuous⟩
    (lipschitz_holePhysicalCircleInclusion hR base Z hcircle hZ)

theorem holePhysicalCircleTraceCLM_values {α : ℝ≥0} (q : Source Z α) (θ : AddCircle (2*Real.pi)) :
    values (holePhysicalCircleTraceCLM hR base Z hcircle hZ α q) θ=
      values q (holePhysicalCircleInclusion base Z hcircle hZ θ) := rfl

theorem holePhysicalCircleTraceCLM_component_bounds {α : ℝ≥0} (q : Source Z α) :
    ‖values (holePhysicalCircleTraceCLM hR base Z hcircle hZ α q)‖≤‖values q‖ ∧
    ‖quotient (holePhysicalCircleTraceCLM hR base Z hcircle hZ α q)‖≤(2*R)^(α : ℝ)*‖quotient q‖ := by
  exact ⟨norm_values_lipschitzSourcePullback_le _ (lipschitz_holePhysicalCircleInclusion hR base Z hcircle hZ) q,
    norm_quotient_lipschitzSourcePullback_le _ (lipschitz_holePhysicalCircleInclusion hR base Z hcircle hZ) q⟩

theorem holePhysicalCircleTraceCLM_scaled_norm_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (q : Source Z α) :
    sourceScaledHolderNorm 1 (holePhysicalCircleTraceCLM hR base Z hcircle hZ α q)≤
      2*sourceScaledHolderNorm R q := by
  have hb := holePhysicalCircleTraceCLM_component_bounds hR base Z hcircle hZ q
  have hp : (2 : ℝ)^(α : ℝ)≤2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) hα1).trans_eq (by rw [Real.rpow_one])
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq,Real.one_rpow,one_mul]
  calc
    _ ≤ ‖values q‖+(2*R)^(α : ℝ)*‖quotient q‖ := add_le_add hb.1 hb.2
    _ = ‖values q‖+((2 : ℝ)^(α : ℝ)*R^(α : ℝ))*‖quotient q‖ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ)≤2) hR]
    _ ≤ 2*‖values q‖+(2*R^(α : ℝ))*‖quotient q‖ :=
      add_le_add (by linarith [norm_nonneg (values q)])
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (norm_nonneg _))
    _ = _ := by ring

end
end Steklov.Realization.Analytic
