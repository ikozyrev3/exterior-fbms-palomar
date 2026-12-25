module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.HoleDyadicPoissonSource

@[expose] public section

/-! Joint physical first-derivative bounds via the actual inverse radial multiplier. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_c67e88d7_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeDyadicPoissonGradientSource {α : ℝ≥0} (hα1 : (α : ℝ)<1) (R s : ℝ)
    (q : Source (AddCircle (2*Real.pi)) α)
    (hm : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) : Source HoleDyadicCylinder α :=
  (1/s) • sourceProduct (holeDyadicInverseRadiusSource hα1.le)
    (holeDyadicPoissonSource hα1 R s q hm)

theorem norm_holeDyadicPoissonGradientSource_le {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hm : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeDyadicPoissonGradientSource hα1 R s q hm‖≤
      (16*R/s^2)*(weightedPoissonJointConstant α*‖q‖) := by
  have hs0 := hR.trans_le hs
  rw [holeDyadicPoissonGradientSource,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(1 : ℝ)/s)]
  have hi := norm_holeDyadicInverseRadiusSource_le (α := α) hα1.le
  have hp := norm_holeDyadicPoissonSource_le hR hs hα1 q hm
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ)≤2)) hp
    (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*2)
  calc
    _ ≤ (1/s)*(2*‖holeDyadicInverseRadiusSource hα1.le‖*‖holeDyadicPoissonSource hα1 R s q hm‖) :=
      mul_le_mul_of_nonneg_left (norm_sourceProduct_le _ _) (by positivity)
    _ ≤ (1/s)*((2*2)*(4*(R/s)*(weightedPoissonJointConstant α*‖q‖))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem holeDyadicPoissonGradientSource_values {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hm : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) (p : HoleDyadicCylinder) :
    values (holeDyadicPoissonGradientSource hα1 R s q hm) p=
      (1/(s*p.1.val))*values (holeExteriorPoissonSource hR
        (hs.trans (le_mul_of_one_le_right (hR.trans_le hs).le p.1.property.1)) q) p.2 := by
  change (1/s)*(p.1.val⁻¹*values (holeDyadicPoissonSource hα1 R s q hm) p)=_
  rw [holeDyadicPoissonSource_values hR hs,holeExteriorPoissonContinuous_source_values]
  ring


end Steklov.Realization.Analytic
