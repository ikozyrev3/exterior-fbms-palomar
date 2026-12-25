module

public import SteklovLean.Realization.Analytic.FilledConormalMultiplierSource
public import SteklovLean.Realization.Analytic.FilledConormalTanhSource

@[expose] public section

/-! Actual compatible C1,alpha metric multiplier difference, constructed
from its genuine derivative, with uniform norm O(R). -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_03c4dd3d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d R : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0≤R) (hR1 : R≤1) (hα1 : (α : ℝ)≤1)
local notation "A" => (1+2*Real.exp 2)
local notation "k" => filledDoublingScale d t.val
local notation "F" => filledConormalMultiplierDifference (R := R) hd0 hd t
local notation "G" => filledConormalMultiplierAngularDerivative (R := R) hd0 hd t

def filledConormalRatioSource : Source (AddCircle (2*Real.pi)) α :=
  boundedLipschitzHolderSource hα1 ⟨fun θ => F θ+1,by fun_prop⟩ A (2*A)
    (fun θ => by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
      simpa only [filledConormalMultiplierDifference,ContinuousMap.coe_mk,circleFirstCosine_real,sub_add_cancel,
        filledConormalMultiplier] using filledConormalMultiplier_abs_le hd0 hd t hR hR1 x)
    (by positivity)
    (circle_lipschitz_of_derivative_bound _ G
      (fun x => (filledConormalMultiplierDifference_hasDerivAt hd0 hd t x).add_const 1)
      (fun θ => (filledConormalMultiplierAngularDerivative_bound hd0 hd t hR hR1 θ).trans
        (mul_le_of_le_one_right (by positivity : 0≤2*A) hR1)))

theorem norm_filledConormalRatioSource_le : ‖filledConormalRatioSource hd0 hd t hR hR1 hα1‖≤2*A :=
  (norm_boundedLipschitzHolderSource_le hα1 _ A (2*A) (by positivity) _ (by positivity) _).trans_eq (by simp)

def filledConormalDerivativeSource : Source (AddCircle (2*Real.pi)) α :=
  (R/k) • sourceProduct
    (sourceProduct (filledConormalRatioSource hd0 hd t hR hR1 hα1)
      (filledConormalTanhSource hd0 hd t hR hR1 hα1))
    (realAngularModeSource true 1 α hα1)

theorem filledConormalDerivativeSource_values (θ : AddCircle (2*Real.pi)) :
    values (filledConormalDerivativeSource hd0 hd t hR hR1 hα1) θ=G θ := by
  change (R/k)*((F θ+1)*Real.tanh (t.val+R*circleCosine (2*Real.pi) 1 θ/k)*
    values (realAngularModeSource true 1 α hα1) θ)=_
  rw [realAngularModeSource_values]
  change (R/k)*((F θ+1)*Real.tanh (t.val+R*circleCosine (2*Real.pi) 1 θ/k)*
    circleSine (2*Real.pi) 1 θ)=_
  unfold filledConormalMultiplierAngularDerivative
  ring

theorem norm_filledConormalDerivativeSource_le :
    ‖filledConormalDerivativeSource hd0 hd t hR hR1 hα1‖≤64*A*R := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hlo : 1/2≤k := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have hκ : R/k≤2*R := (div_le_iff₀ hk).mpr (by nlinarith)
  have hs : ‖realAngularModeSource true 1 α hα1‖≤2 := by
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using norm_realAngularModeSource_le true (by norm_num : 1≤(1 : ℕ)) α hα1
  have hi := (norm_sourceProduct_le (filledConormalRatioSource hd0 hd t hR hR1 hα1)
    (filledConormalTanhSource hd0 hd t hR hR1 hα1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_filledConormalRatioSource_le hd0 hd t hR hR1 hα1)
        (by norm_num : (0 : ℝ)≤2)) (norm_filledConormalTanhSource_le hd0 hd t hR hR1 hα1)
        (norm_nonneg _) (by positivity))
  have ho := (norm_sourceProduct_le _ (realAngularModeSource true 1 α hα1)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ)≤2)) hs (norm_nonneg _) (by positivity))
  unfold filledConormalDerivativeSource
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hR hk.le)]
  exact (mul_le_mul hκ ho (norm_nonneg _) (by positivity)).trans_eq (by ring)

def filledConormalMultiplierDifferenceC1Jet : CircleC1Jet α := by
  refine ⟨(filledConormalMultiplierDifferenceSource hd0 hd t hR hR1 hα1,
    filledConormalDerivativeSource hd0 hd t hR hR1 hα1),?_⟩
  apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
  intro x
  rw [filledConormalDerivativeSource_values]
  exact filledConormalMultiplierDifference_hasDerivAt hd0 hd t x

theorem norm_filledConormalMultiplierDifferenceC1Jet_le :
    ‖filledConormalMultiplierDifferenceC1Jet hd0 hd t hR hR1 hα1‖≤64*A*R := by
  apply max_le
  · exact (norm_filledConormalMultiplierDifferenceSource_le hd0 hd t hR hR1 hα1).trans (by nlinarith [mul_nonneg (show 0≤A by positivity) hR])
  · exact norm_filledConormalDerivativeSource_le hd0 hd t hR hR1 hα1

end
end Steklov.Realization.Analytic
