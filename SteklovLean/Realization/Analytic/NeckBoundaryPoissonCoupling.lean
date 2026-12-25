module

public import SteklovLean.Realization.Analytic.NeckCrossPoissonContraction

@[expose] public section

/-! A genuine uniformly bounded inverse of the two-end Poisson boundary coupling. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_94aca3ea_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev CircleHolderMeanZeroPair (α : ℝ≥0) := CircleHolderMeanZero α × CircleHolderMeanZero α

def neckCrossPoissonSwapCLM {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) :
    CircleHolderMeanZeroPair α →L[ℝ] CircleHolderMeanZeroPair α :=
  ((neckCrossPoissonCLM hS α).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((neckCrossPoissonCLM hS α).comp (ContinuousLinearMap.fst ℝ _ _))

theorem norm_neckCrossPoissonSwapCLM_le {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) :
    ‖neckCrossPoissonSwapCLM hS α‖ ≤ (1/2 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  have h (v : CircleHolderMeanZero α) : ‖neckCrossPoissonCLM hS α v‖ ≤ (1/2 : ℝ)*‖v‖ :=
    ((neckCrossPoissonCLM hS α).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_neckCrossPoissonCLM_le hS α) (norm_nonneg v))
  change max ‖neckCrossPoissonCLM hS α q.2‖ ‖neckCrossPoissonCLM hS α q.1‖ ≤ (1/2 : ℝ)*max ‖q.1‖ ‖q.2‖
  exact max_le ((h q.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    ((h q.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))

def neckBoundaryPoissonCouplingUnit {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) :
    (CircleHolderMeanZeroPair α →L[ℝ] CircleHolderMeanZeroPair α)ˣ :=
  Units.oneSub (-(neckCrossPoissonSwapCLM hS α)) (by
    exact (norm_neg (neckCrossPoissonSwapCLM hS α)).trans_lt
      (lt_of_le_of_lt (norm_neckCrossPoissonSwapCLM_le hS α) (by norm_num)))

def neckBoundaryPoissonInverseCLM {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) :
    CircleHolderMeanZeroPair α →L[ℝ] CircleHolderMeanZeroPair α :=
  ↑(neckBoundaryPoissonCouplingUnit hS α)⁻¹

theorem neckBoundaryPoissonInverse_equation {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0)
    (q : CircleHolderMeanZeroPair α) :
    neckBoundaryPoissonInverseCLM hS α q+
      neckCrossPoissonSwapCLM hS α (neckBoundaryPoissonInverseCLM hS α q) = q := by
  have h := congrArg (fun L : CircleHolderMeanZeroPair α →L[ℝ] CircleHolderMeanZeroPair α => L q)
    (Units.val_inv (neckBoundaryPoissonCouplingUnit hS α))
  change (1-(-(neckCrossPoissonSwapCLM hS α))) (neckBoundaryPoissonInverseCLM hS α q) = q at h
  simpa only [sub_apply,neg_apply,neg_neg,
    one_apply_eq_self,sub_neg_eq_add] using! h


theorem neckBoundaryPoissonInverse_left_equation {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0)
    (q : CircleHolderMeanZeroPair α) :
    (neckBoundaryPoissonInverseCLM hS α q).1+
      neckCrossPoissonCLM hS α (neckBoundaryPoissonInverseCLM hS α q).2 = q.1 := by
  exact congrArg Prod.fst (neckBoundaryPoissonInverse_equation hS α q)

theorem neckBoundaryPoissonInverse_right_equation {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0)
    (q : CircleHolderMeanZeroPair α) :
    (neckBoundaryPoissonInverseCLM hS α q).2+
      neckCrossPoissonCLM hS α (neckBoundaryPoissonInverseCLM hS α q).1 = q.2 := by
  exact congrArg Prod.snd (neckBoundaryPoissonInverse_equation hS α q)

theorem norm_neckBoundaryPoissonInverse_apply_le {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0)
    (q : CircleHolderMeanZeroPair α) : ‖neckBoundaryPoissonInverseCLM hS α q‖ ≤ 2*‖q‖ := by
  have he := neckBoundaryPoissonInverse_equation hS α q
  have hd : neckBoundaryPoissonInverseCLM hS α q =
      q-(neckCrossPoissonSwapCLM hS α) (neckBoundaryPoissonInverseCLM hS α q) := eq_sub_iff_add_eq.mpr he
  have hb := ((neckCrossPoissonSwapCLM hS α).le_opNorm (neckBoundaryPoissonInverseCLM hS α q)).trans
    (mul_le_mul_of_nonneg_right (norm_neckCrossPoissonSwapCLM_le hS α) (norm_nonneg _))
  have ht := norm_sub_le q (neckCrossPoissonSwapCLM hS α (neckBoundaryPoissonInverseCLM hS α q))
  rw [← hd] at ht
  linarith


end Steklov.Realization.Analytic.Neck
