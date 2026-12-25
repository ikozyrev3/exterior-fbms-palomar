module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryDecay
public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen

@[expose] public section

/-! Actual boundary Hessian amplitudes inherit exponential damping from the original source. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def globalFlatBoundaryAmplitude {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (sine : Bool) (n : ℕ) (s : ℝ) : ℝ :=
  flatBoundaryCorrection (n : ℝ) S
    (wholeLineFlatGreen (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)) (-S))
    (wholeLineFlatGreen (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)) S) s

def globalFlatBoundaryHessianAmplitude {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (sine : Bool) (k : ℕ) (s : ℝ) : ℝ :=
  2*((k+2 : ℕ) : ℝ)^2*globalFlatBoundaryAmplitude S q sine (k+2) s

theorem continuous_globalFlatBoundaryHessianAmplitude {α : ℝ≥0} (S : ℝ)
    (q : Source GlobalAngularCylinder α) (sine : Bool) (k : ℕ) :
    Continuous (globalFlatBoundaryHessianAmplitude S q sine k) :=
  continuous_const.mul (contDiff_flatBoundaryCorrection _ _ _ _).continuous

theorem abs_globalFlatBoundaryHessianAmplitude_le {S δ s : ℝ} (hS : 0 < S)
    (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (k : ℕ) :
    |globalFlatBoundaryHessianAmplitude S q sine k s| ≤
      4*‖q‖*Real.exp (-((k+2 : ℕ) : ℝ)*δ) := by
  have hn : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
  have h := abs_flatGreenBoundaryCorrection_interior_decay hn hS hδ hs
    (globalSourceMomentBounded q sine ((k+2 : ℕ) : ℤ))
  unfold globalFlatBoundaryHessianAmplitude globalFlatBoundaryAmplitude
  rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2*((k+2 : ℕ) : ℝ)^2)]
  calc
    _ ≤ (2*((k+2 : ℕ) : ℝ)^2)*
        ((2*‖globalSourceMomentBounded q sine ((k+2 : ℕ) : ℤ)‖/((k+2 : ℕ) : ℝ)^2)*
          Real.exp (-((k+2 : ℕ) : ℝ)*δ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4*‖globalSourceMomentBounded q sine ((k+2 : ℕ) : ℤ)‖*
        Real.exp (-((k+2 : ℕ) : ℝ)*δ) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_globalSourceMomentBounded_le q sine _) (by norm_num))
      (Real.exp_pos _).le

end Steklov.Realization.Analytic.Neck
