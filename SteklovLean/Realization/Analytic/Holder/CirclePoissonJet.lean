module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonKernel
public import SteklovLean.Realization.Analytic.Holder.CirclePositiveAverageJet

@[expose] public section

/-! # Uniform angular C²,α control for the actual Poisson family
This is angular jet control, not a full radial or cylindrical Schauder estimate.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory

def circlePoissonC2Jet {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {α : ℝ≥0} (f : CircleC2Jet α) : CircleC2Jet α :=
  circleKernelAverageC2Jet ⟨circlePoissonKernel r, continuous_circlePoissonKernel hr0 hr1⟩
    (circlePoissonKernel_nonneg hr0 hr1) (integral_circlePoissonKernel hr0 hr1) f

theorem norm_circlePoissonC2Jet_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {α : ℝ≥0} (f : CircleC2Jet α) :
    ‖circlePoissonC2Jet hr0 hr1 f‖ ≤ ‖f‖ := norm_circleKernelAverageC2Jet_le _ _ _ f

@[simp] theorem circlePoissonC2Jet_value {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {α : ℝ≥0}
    (f : CircleC2Jet α) (x : AddCircle (2 * Real.pi)) :
    (circlePoissonC2Jet hr0 hr1 f).val.1 x =
      ∫ y, circlePoissonKernel r y * f.val.1 (x - y) ∂AddCircle.haarAddCircle := rfl

@[simp] theorem circlePoissonC2Jet_first {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {α : ℝ≥0}
    (f : CircleC2Jet α) (x : AddCircle (2 * Real.pi)) :
    (circlePoissonC2Jet hr0 hr1 f).val.2.1 x =
      ∫ y, circlePoissonKernel r y * f.val.2.1 (x - y) ∂AddCircle.haarAddCircle := rfl

@[simp] theorem circlePoissonC2Jet_second {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {α : ℝ≥0}
    (f : CircleC2Jet α) (x : AddCircle (2 * Real.pi)) :
    values (circlePoissonC2Jet hr0 hr1 f).val.2.2 x =
      ∫ y, circlePoissonKernel r y * values f.val.2.2 (x - y) ∂AddCircle.haarAddCircle := rfl

end Steklov.Realization.Analytic.Holder
