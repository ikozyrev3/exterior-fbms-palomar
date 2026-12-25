module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonKernel
public import SteklovLean.Realization.Analytic.Holder.CirclePositiveAverage

@[expose] public section

/-! # Contractive actual Poisson averaging in the complete angular Hölder carrier
The operator uses the genuine disk kernel and the actual quotient-circle
metric. There is no exponent loss and the bound is uniform as r approaches 1.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_e4fe180e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonSourceCLM {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ≥0) :
    Source (AddCircle (2 * Real.pi)) α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  circleKernelAverageCLM ⟨circlePoissonKernel r, continuous_circlePoissonKernel hr0 hr1⟩
    (circlePoissonKernel_nonneg hr0 hr1) (integral_circlePoissonKernel hr0 hr1) α

@[simp] theorem circlePoissonSourceCLM_values {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ≥0)
    (q : Source (AddCircle (2 * Real.pi)) α) (x : AddCircle (2 * Real.pi)) :
    values (circlePoissonSourceCLM hr0 hr1 α q) x =
      ∫ y, circlePoissonKernel r y * values q (x - y) ∂AddCircle.haarAddCircle := rfl

theorem norm_circlePoissonSourceCLM_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ≥0) :
    ‖circlePoissonSourceCLM hr0 hr1 α‖ ≤ 1 :=
  norm_circleKernelAverageCLM_le _ _ _ α

theorem norm_circlePoissonSource_apply_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ≥0)
    (q : Source (AddCircle (2 * Real.pi)) α) : ‖circlePoissonSourceCLM hr0 hr1 α q‖ ≤ ‖q‖ := by
  exact ((circlePoissonSourceCLM hr0 hr1 α).le_opNorm q).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_circlePoissonSourceCLM_le hr0 hr1 α) (norm_nonneg q))

theorem circlePoissonSource_holder {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ≥0)
    (q : Source (AddCircle (2 * Real.pi)) α) (x y : AddCircle (2 * Real.pi)) :
    |values (circlePoissonSourceCLM hr0 hr1 α q) x - values (circlePoissonSourceCLM hr0 hr1 α q) y| ≤
      ‖q‖ * dist x y ^ (α : ℝ) :=
  (values_holder_bound _ x y).trans (mul_le_mul_of_nonneg_right
    (norm_circlePoissonSource_apply_le hr0 hr1 α q) (by positivity))

end Steklov.Realization.Analytic.Holder
