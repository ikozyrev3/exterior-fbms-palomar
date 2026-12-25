module

public import SteklovLean.Realization.Analytic.FilledZeroHalfLineSource
public import SteklovLean.Realization.Analytic.Holder.CircleProjection
public import SteklovLean.Realization.Analytic.Holder.NoncompactAngularAverage

@[expose] public section

/-! Genuine Holder sources and their real Fourier coefficients on the entire
closed half-cylinder. No compact radial base or coefficient sequence is assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set MeasureTheory Holder
local instance localInstance_86220575_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev FilledCylinder (a : ℝ) := Ici a × AddCircle (2*Real.pi)
abbrev FilledCylinderSource (a : ℝ) (α : ℝ≥0) := Source (FilledCylinder a) α

def filledCircleWeight (sine : Bool) (n : ℕ) : AddCircle (2*Real.pi) → ℝ :=
  if sine then circleSine (2*Real.pi) (n : ℤ) else circleCosine (2*Real.pi) (n : ℤ)

theorem continuous_filledCircleWeight (sine : Bool) (n : ℕ) : Continuous (filledCircleWeight sine n) := by
  cases sine
  · exact continuous_circleCosine _ _
  · exact continuous_circleSine _ _

theorem abs_filledCircleWeight_le_one (sine : Bool) (n : ℕ) (θ : AddCircle (2*Real.pi)) :
    |filledCircleWeight sine n θ|≤1 := by
  cases sine
  · exact abs_circleCosine_le_one _ _ _
  · exact abs_circleSine_le_one _ _ _

def filledCylinderCoefficientSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) : Source (Ici a) α :=
  (2:ℝ) • noncompactAngularAverageSource AddCircle.haarAddCircle (filledCircleWeight sine n)
    (continuous_filledCircleWeight sine n) (abs_filledCircleWeight_le_one sine n) hα f

theorem filledCylinderCoefficientSource_values {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (t : Ici a) :
    values (filledCylinderCoefficientSource hα f sine n) t=
      2*∫ θ, filledCircleWeight sine n θ*values f (t,θ) ∂AddCircle.haarAddCircle := rfl

theorem norm_filledCylinderCoefficientSource_le {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) :
    ‖filledCylinderCoefficientSource hα f sine n‖≤2*‖f‖ := by
  unfold filledCylinderCoefficientSource
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left
    (norm_noncompactAngularAverageSource_le _ _ _ _ hα f) (by norm_num)

def filledCylinderPhysicalSource {a : ℝ} {α : ℝ≥0} (δ : ℝ)
    (f : FilledCylinderSource a α) (t : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  Real.exp (-δ*t)*values f (halfLineRetraction a t,θ)


def filledCylinderModeSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (δ : ℝ)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) : ℝ → ℝ :=
  filledZeroSourceExtension δ (filledCylinderCoefficientSource hα f sine n)

theorem filledCylinderModeSource_eq_integral {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (δ : ℝ)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (t : ℝ) :
    filledCylinderModeSource hα δ f sine n t=
      2*∫ θ, filledCircleWeight sine n θ*filledCylinderPhysicalSource δ f t θ ∂AddCircle.haarAddCircle := by
  unfold filledCylinderModeSource filledZeroSourceExtension
  rw [filledCylinderCoefficientSource_values]
  unfold filledCylinderPhysicalSource
  have he : (fun θ => filledCircleWeight sine n θ*(Real.exp (-δ*t)*values f (halfLineRetraction a t,θ)))=
      (fun θ => Real.exp (-δ*t)*(filledCircleWeight sine n θ*values f (halfLineRetraction a t,θ))) := by
    funext θ
    ring
  rw [he,integral_const_mul]
  ring

theorem continuous_filledCylinderModeSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (δ : ℝ)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) :
    Continuous (filledCylinderModeSource hα δ f sine n) :=
  continuous_filledZeroSourceExtension δ _

theorem filledCylinderModeSource_decay {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (δ : ℝ)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (t : ℝ) :
    |filledCylinderModeSource hα δ f sine n t|≤(2*‖f‖)*Real.exp (-δ*t) := by
  have h := filledZeroSourceExtension_decay δ (filledCylinderCoefficientSource hα f sine n) t
  have hn : ‖values (filledCylinderCoefficientSource hα f sine n)‖≤2*‖f‖ :=
    (norm_fst_le (filledCylinderCoefficientSource hα f sine n).val).trans
      (norm_filledCylinderCoefficientSource_le hα f sine n)
  exact h.trans (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)

end Steklov.Realization.Analytic
