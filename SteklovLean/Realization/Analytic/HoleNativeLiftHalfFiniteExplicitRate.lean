module

public import SteklovLean.Realization.Analytic.ReceivingExplicitCommonRadiusLogRate

@[expose] public section

/-! Explicit geometric rate constant for actual simultaneous full traces.
The finite maximum has no cardinality factor, and includes empty families. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter
local instance localInstance_9fd78223_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def finiteReceivingHalfExplicitLogRateConstant {ι : Type*} (I : Finset ι)
    (α : ℝ≥0) (δ L d t : ℝ) (b a : ι→ℝ) : ℝ :=
  ‖fun i : I => receivingHalfExplicitTraceLogRateConstant α δ L d t (b i.val) (a i.val)‖

theorem finiteReceivingHalfExplicitLogRateConstant_nonneg {ι : Type*} (I : Finset ι)
    (α : ℝ≥0) (δ L d t : ℝ) (b a : ι→ℝ) :
    0≤finiteReceivingHalfExplicitLogRateConstant I α δ L d t b a := norm_nonneg _

theorem finite_receivingHalf_common_radius_le_explicit_log_rate {ι : Type*}
    (I : Finset ι) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (δ L d t : ℝ) (b a : ι→ℝ)
    (hb : ∀ i∈I, 0≤b i) (ha : ∀ i∈I, 0≤a i)
    {R : ℝ} (hR : 0≤R) (hR1 : R≤1) : ∀ i∈I,
    receivingHalfCommonRadiusTraceCoefficient α δ L d t (b i) (a i) R≤
      finiteReceivingHalfExplicitLogRateConstant I α δ L d t b a*R*(1+|Real.log R|)^2 := by
  intro i hi
  let c : I→ℝ := fun j => receivingHalfExplicitTraceLogRateConstant α δ L d t (b j.val) (a j.val)
  let j : I := ⟨i,hi⟩
  have hn : |c j|≤‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c j
  have hc : c j≤‖c‖ := (le_abs_self _).trans hn
  exact (receivingHalfCommonRadiusTraceCoefficient_le_explicit_log_rate hα hα1 δ L d t
    (hb i hi) (ha i hi) hR hR1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hR) (sq_nonneg _))


end Steklov.Realization.Analytic
