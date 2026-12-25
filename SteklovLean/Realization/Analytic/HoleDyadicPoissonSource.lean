module

public import SteklovLean.Realization.Analytic.Holder.SourceProduct
public import SteklovLean.Realization.Analytic.HoleDyadicPoissonCoordinates

@[expose] public section

/-! Joint normalized dyadic Hölder estimates with the actual exterior decay factor. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_c7bf55ae_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeDyadicInverseRadius : C(HoleDyadicCylinder,ℝ) :=
  ⟨fun p => p.1.val⁻¹, (continuous_subtype_val.comp continuous_fst).inv₀
    (fun p => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) p.1.property.1))⟩

theorem holeDyadicInverseRadius_bound (p : HoleDyadicCylinder) :
    |holeDyadicInverseRadius p|≤1 := by
  change |p.1.val⁻¹|≤1
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) p.1.property.1)),← one_div]
  exact (div_le_one (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) p.1.property.1)).mpr p.1.property.1

theorem holeDyadicInverseRadius_lipschitz (p q : HoleDyadicCylinder) :
    |holeDyadicInverseRadius p-holeDyadicInverseRadius q|≤1*dist p q := by
  have hp : 0<p.1.val := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) p.1.property.1
  have hq : 0<q.1.val := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) q.1.property.1
  change |p.1.val⁻¹-q.1.val⁻¹|≤1*max |p.1.val-q.1.val| (dist p.2 q.2)
  rw [inv_sub_inv hp.ne' hq.ne',abs_div,abs_of_pos (mul_pos hp hq),abs_sub_comm,one_mul]
  exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le p.1.property.1 q.1.property.1)).trans (le_max_left _ _)

def holeDyadicInverseRadiusSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source HoleDyadicCylinder α :=
  boundedLipschitzHolderSource hα1 holeDyadicInverseRadius 1 1 holeDyadicInverseRadius_bound
    (by norm_num) holeDyadicInverseRadius_lipschitz

theorem norm_holeDyadicInverseRadiusSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖holeDyadicInverseRadiusSource hα1‖≤2 := by
  exact (norm_boundedLipschitzHolderSource_le hα1 holeDyadicInverseRadius 1 1
    (by norm_num) holeDyadicInverseRadius_bound (by norm_num) holeDyadicInverseRadius_lipschitz).trans (by norm_num)

def holeDyadicPoissonSource {α : ℝ≥0} (hα1 : (α : ℝ)<1) (R s : ℝ)
    (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) : Source HoleDyadicCylinder α :=
  (R/s) • sourceProduct (holeDyadicInverseRadiusSource hα1.le)
    (holeDyadicWeightedPoissonSource hα1 R s q hmean)

theorem norm_holeDyadicPoissonSource_le {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) :
    ‖holeDyadicPoissonSource hα1 R s q hmean‖≤
      4*(R/s)*(weightedPoissonJointConstant α*‖q‖) := by
  have hRs : 0≤R/s := (div_pos hR (hR.trans_le hs)).le
  rw [holeDyadicPoissonSource,norm_smul,Real.norm_eq_abs,abs_of_nonneg hRs]
  apply (mul_le_mul_of_nonneg_left (norm_sourceProduct_le _ _) hRs).trans
  have hi := norm_holeDyadicInverseRadiusSource_le hα1.le
  have hw := norm_holeDyadicWeightedPoissonSource_le hα1 R s q hmean
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ)≤2)) hw
    (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*2)
  nlinarith [mul_le_mul_of_nonneg_left h hRs]

theorem holeDyadicPoissonSource_values {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα1 : (α : ℝ)<1) (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0) (p : HoleDyadicCylinder) :
    values (holeDyadicPoissonSource hα1 R s q hmean) p=
      holeExteriorPoissonContinuous hR ⟨values q,(values q).continuous⟩
        ⟨s*p.1.val,hs.trans (le_mul_of_one_le_right (hR.trans_le hs).le p.1.property.1)⟩ p.2 := by
  change (R/s)*(p.1.val⁻¹*values (holeDyadicWeightedPoissonSource hα1 R s q hmean) p)=_
  rw [holeDyadicWeightedPoissonSource_values hR hs]
  have hp : p.1.val≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) p.1.property.1)
  field_simp [hR.ne', (hR.trans_le hs).ne', hp]

end Steklov.Realization.Analytic
