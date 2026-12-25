module

public import SteklovLean.Realization.Analytic.NeckCirclePoissonMeanZero

@[expose] public section

/-! The genuine end-to-end Poisson operator is uniformly strictly contractive on mean-zero Holder data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_051b9c66_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleMeanZeroPoissonLinear {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3) (α : ℝ≥0) :
    CircleHolderMeanZero α →ₗ[ℝ] CircleHolderMeanZero α where
  toFun q := ⟨circlePoissonSourceCLM hr0 (show r < 1 by linarith) α q.val,by
    change circleHolderMeanCLM α _ = 0
    rw [circleHolderMeanCLM_poisson]
    exact q.property⟩
  map_add' q v := by apply Subtype.ext; exact map_add (circlePoissonSourceCLM hr0 (by linarith) α) q.val v.val
  map_smul' c q := by apply Subtype.ext; exact map_smul (circlePoissonSourceCLM hr0 (by linarith) α) c q.val

def circleMeanZeroPoissonCLM {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3) (α : ℝ≥0) :
    CircleHolderMeanZero α →L[ℝ] CircleHolderMeanZero α :=
  (circleMeanZeroPoissonLinear hr0 hr1 α).mkContinuous (1/2)
    (fun q => norm_circlePoissonSourceCLM_mean_zero_le hr0 hr1 α q.val q.property)

theorem norm_circleMeanZeroPoissonCLM_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/3) (α : ℝ≥0) :
    ‖circleMeanZeroPoissonCLM hr0 hr1 α‖ ≤ (1/2 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  exact norm_circlePoissonSourceCLM_mean_zero_le hr0 hr1 α q.val q.property

theorem exp_neg_two_mul_le_third {S : ℝ} (hS : 1 ≤ S) : Real.exp (-(2*S)) ≤ (1 : ℝ)/3 := by
  rw [Real.exp_neg]
  rw [← one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 3)).mpr
  linarith [Real.add_one_le_exp (2*S)]

def neckCrossPoissonCLM {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) :
    CircleHolderMeanZero α →L[ℝ] CircleHolderMeanZero α :=
  circleMeanZeroPoissonCLM (Real.exp_pos _).le (exp_neg_two_mul_le_third hS) α

theorem neckCrossPoissonCLM_values {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0)
    (q : CircleHolderMeanZero α) (θ : AddCircle (2*Real.pi)) :
    values (neckCrossPoissonCLM hS α q).val θ =
      circlePoissonFamily (Real.exp (-(2*S))) (sourceToContinuousCLM α q.val) θ := by
  exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F θ)
    (sourceToContinuous_circlePoissonSourceCLM (Real.exp_pos _).le (by
      have h := exp_neg_two_mul_le_third hS
      linarith) α q.val)

theorem norm_neckCrossPoissonCLM_le {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) :
    ‖neckCrossPoissonCLM hS α‖ ≤ (1/2 : ℝ) := norm_circleMeanZeroPoissonCLM_le _ _ α

end Steklov.Realization.Analytic.Neck
