module

public import SteklovLean.Realization.Analytic.FilledCylinderSource

@[expose] public section

/-! Actual mean source on the full half-cylinder and its exact physical
angular-average interpretation, without a compact radial base. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder MeasureTheory
local instance localInstance_947afca2_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderMeanSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (f : FilledCylinderSource a α) : Source (Ici a) α :=
  noncompactAngularAverageSource AddCircle.haarAddCircle (fun _ => 1)
    continuous_const (fun _ => by norm_num) hα f

theorem filledCylinderMeanSource_values {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (f : FilledCylinderSource a α) (t : Ici a) :
    values (filledCylinderMeanSource hα f) t=∫ θ, values f (t,θ) ∂AddCircle.haarAddCircle := by
  change (∫ θ, (1:ℝ)*values f (t,θ) ∂AddCircle.haarAddCircle)=_
  simp only [one_mul]

theorem norm_filledCylinderMeanSource_le {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (f : FilledCylinderSource a α) : ‖filledCylinderMeanSource hα f‖≤‖f‖ :=
  norm_noncompactAngularAverageSource_le AddCircle.haarAddCircle (fun _ => 1)
    continuous_const (fun _ => by norm_num) hα f

def filledCylinderPhysicalMeanSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (δ : ℝ) (f : FilledCylinderSource a α) : ℝ → ℝ :=
  filledZeroSourceExtension δ (filledCylinderMeanSource hα f)

theorem filledCylinderPhysicalMeanSource_eq_integral {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (δ : ℝ) (f : FilledCylinderSource a α) (t : ℝ) :
    filledCylinderPhysicalMeanSource hα δ f t=
      ∫ θ, filledCylinderPhysicalSource δ f t θ ∂AddCircle.haarAddCircle := by
  unfold filledCylinderPhysicalMeanSource filledZeroSourceExtension
  rw [filledCylinderMeanSource_values]
  unfold filledCylinderPhysicalSource
  rw [integral_const_mul]

theorem continuous_filledCylinderPhysicalMeanSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (δ : ℝ) (f : FilledCylinderSource a α) : Continuous (filledCylinderPhysicalMeanSource hα δ f) :=
  continuous_filledZeroSourceExtension δ _

theorem filledCylinderPhysicalMeanSource_decay {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (δ : ℝ) (f : FilledCylinderSource a α) (t : ℝ) :
    |filledCylinderPhysicalMeanSource hα δ f t|≤‖f‖*Real.exp (-δ*t) := by
  have h := filledZeroSourceExtension_decay δ (filledCylinderMeanSource hα f) t
  have hn : ‖values (filledCylinderMeanSource hα f)‖≤‖f‖ :=
    (norm_fst_le (filledCylinderMeanSource hα f).val).trans (norm_filledCylinderMeanSource_le hα f)
  exact h.trans (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)

end Steklov.Realization.Analytic
