module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryFirstDecay
public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen

@[expose] public section

/-! Actual signed real mixed boundary amplitudes with source-derived exponential bounds. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def globalFlatMixedBoundaryAmplitude {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (sine : Bool) (k : ℕ) (s : ℝ) : ℝ :=
  2*(if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))*
    flatBoundaryCorrectionFirst ((k+2 : ℕ) : ℝ) S
      (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (globalSourceMomentBounded q (!sine) ((k+2 : ℕ) : ℤ)) (-S))
      (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (globalSourceMomentBounded q (!sine) ((k+2 : ℕ) : ℤ)) S) s

theorem continuous_globalFlatMixedBoundaryAmplitude {α : ℝ≥0} (S : ℝ)
    (q : Source GlobalAngularCylinder α) (sine : Bool) (k : ℕ) :
    Continuous (globalFlatMixedBoundaryAmplitude S q sine k) :=
  continuous_const.mul (continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_flatBoundaryCorrectionFirst _ _ _ _ s).continuousAt)

theorem abs_globalFlatMixedBoundaryAmplitude_le {S δ s : ℝ} (hS : 1 ≤ S)
    (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (k : ℕ) :
    |globalFlatMixedBoundaryAmplitude S q sine k s| ≤ 16*‖q‖*Real.exp (-((k+2 : ℕ) : ℝ)*δ) := by
  have hn : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
  have h := abs_flatGreenBoundaryCorrectionFirst_interior_decay
    (show (1 : ℝ) ≤ ((k+2 : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ k+2 by omega)) hS hδ hs
    (globalSourceMomentBounded q (!sine) ((k+2 : ℕ) : ℤ))
  have hc : |2*(if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))| = 2*((k+2 : ℕ) : ℝ) := by
    cases sine <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_neg,abs_neg] <;> exact abs_of_pos (by positivity)
  unfold globalFlatMixedBoundaryAmplitude
  rw [abs_mul,hc]
  calc
    _ ≤ (2*((k+2 : ℕ) : ℝ))*
        ((8*‖globalSourceMomentBounded q (!sine) ((k+2 : ℕ) : ℤ)‖/((k+2 : ℕ) : ℝ))*
          Real.exp (-((k+2 : ℕ) : ℝ)*δ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 16*‖globalSourceMomentBounded q (!sine) ((k+2 : ℕ) : ℤ)‖*
        Real.exp (-((k+2 : ℕ) : ℝ)*δ) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_globalSourceMomentBounded_le q (!sine) _) (by norm_num)) (Real.exp_pos _).le

end Steklov.Realization.Analytic.Neck
