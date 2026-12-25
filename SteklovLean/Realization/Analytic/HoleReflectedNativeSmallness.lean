module

public import SteklovLean.Realization.Analytic.HoleNativePatchSmallness

@[expose] public section

/-! Reflection doubles the Holder remainder; its fixed factor preserves
original-data smallness, also in the positive coupled article regime. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

theorem reflected_native_patch_scalar_domination (A : ℝ) {J : ℝ} (hJ : 0≤J) :
    512*(25*max A 0+130*(8*filledOmegaC2JetBound)*J)≤
      (2*filledNativePatchNormFactor)*(25*max A 0+65*J) := by
  have h := mul_le_mul_of_nonneg_left (native_patch_scalar_domination A hJ) (by norm_num : (0 : ℝ)≤2)
  have hA : 0≤max A 0 := le_max_right _ _
  nlinarith only [h,hA]

def holeReflectedNativeCorrectionPatchBound (α : ℝ≥0) (δ L d t R N : ℝ) : ℝ :=
  2*holeNativeCorrectionPatchBound α δ L d t R N


end Steklov.Realization.Analytic
