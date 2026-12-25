module

public import SteklovLean.Realization.Analytic.FilledCylinderFourierDecay
public import SteklovLean.Realization.Analytic.FilledCylinderMeanSource
public import SteklovLean.Realization.Analytic.Holder.CircleHighProjection
public import SteklovLean.Realization.Analytic.Holder.CircleHolder
public import SteklovLean.Realization.Analytic.Holder.NoncompactProductWeight

@[expose] public section

/-! Exact low/high decomposition of the genuine noncompact half-cylinder
source in its complete Holder carrier. No source Fourier series is assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder MeasureTheory
local instance localInstance_3cdb1d8e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCircleWeight_first_holder (sine : Bool) (α : ℝ≥0) (hα1 : (α : ℝ)≤1)
    (θ φ : AddCircle (2*Real.pi)) :
    |filledCircleWeight sine 1 θ-filledCircleWeight sine 1 φ|≤2*dist θ φ^(α : ℝ) := by
  cases sine
  · simpa [filledCircleWeight] using unitCircleCosine_holder α hα1 θ φ
  · simpa [filledCircleWeight] using unitCircleSine_holder α hα1 θ φ

def filledCylinderMeanLift {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  noncompactProductWeightSource (fun _ : AddCircle (2*Real.pi) => (1:ℝ)) continuous_const 0 le_rfl
    (fun _ => by norm_num) (fun _ _ => by simp) (filledCylinderMeanSource hα f)

def filledCylinderFirstLift {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) (sine : Bool) : FilledCylinderSource a α :=
  noncompactProductWeightSource (filledCircleWeight sine 1) (continuous_filledCircleWeight sine 1) 2 (by norm_num)
    (abs_filledCircleWeight_le_one sine 1) (filledCircleWeight_first_holder sine α hα1)
    (filledCylinderCoefficientSource hα f sine 1)

def filledCylinderLowSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  filledCylinderMeanLift hα f+filledCylinderFirstLift hα hα1 f false+filledCylinderFirstLift hα hα1 f true

def filledCylinderHighSource {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) : FilledCylinderSource a α := f-filledCylinderLowSource hα hα1 f

theorem filledCylinderLowSource_values {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderLowSource hα hα1 f) p=circleLowPart (2*Real.pi) (fun θ => values f (p.1,θ)) p.2 := by
  change values (filledCylinderMeanSource hα f) p.1*1+
    values (filledCylinderCoefficientSource hα f false 1) p.1*filledCircleWeight false 1 p.2+
    values (filledCylinderCoefficientSource hα f true 1) p.1*filledCircleWeight true 1 p.2=_
  rw [filledCylinderMeanSource_values,filledCylinderCoefficientSource_fourierCoeff,
    filledCylinderCoefficientSource_fourierCoeff]
  simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,one_mul,mul_one,filledCircleWeight]
  rfl

theorem filledCylinderHighSource_values {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderHighSource hα hα1 f) p=circleHighPart (2*Real.pi) (fun θ => values f (p.1,θ)) p.2 := by
  change values f p-values (filledCylinderLowSource hα hα1 f) p=_
  rw [filledCylinderLowSource_values]
  rfl

theorem norm_filledCylinderLowSource_le {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) : ‖filledCylinderLowSource hα hα1 f‖≤13*‖f‖ := by
  have hm : ‖filledCylinderMeanLift hα f‖≤‖f‖ := by
    have h := norm_noncompactProductWeightSource_le (fun _ : AddCircle (2*Real.pi) => (1:ℝ)) continuous_const
      0 le_rfl (fun _ => by norm_num) (fun _ _ => by simp) (filledCylinderMeanSource hα f)
    have h' : ‖filledCylinderMeanLift hα f‖≤‖filledCylinderMeanSource hα f‖ := by
      simpa only [filledCylinderMeanLift,add_zero,one_mul] using! h
    exact h'.trans (norm_filledCylinderMeanSource_le hα f)
  have hfirst (sine : Bool) : ‖filledCylinderFirstLift hα hα1 f sine‖≤6*‖f‖ := by
    have h := norm_noncompactProductWeightSource_le (filledCircleWeight sine 1) (continuous_filledCircleWeight sine 1)
      2 (by norm_num) (abs_filledCircleWeight_le_one sine 1) (filledCircleWeight_first_holder sine α hα1)
      (filledCylinderCoefficientSource hα f sine 1)
    have hn := norm_filledCylinderCoefficientSource_le hα f sine 1
    change ‖filledCylinderFirstLift hα hα1 f sine‖≤_ at h
    nlinarith only [h,hn]
  have h0 := norm_add_le (filledCylinderMeanLift hα f) (filledCylinderFirstLift hα hα1 f false)
  have h1 := norm_add_le (filledCylinderMeanLift hα f+filledCylinderFirstLift hα hα1 f false)
    (filledCylinderFirstLift hα hα1 f true)
  unfold filledCylinderLowSource
  linarith only [h0,h1,hm,hfirst false,hfirst true]

theorem norm_filledCylinderHighSource_le {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) : ‖filledCylinderHighSource hα hα1 f‖≤14*‖f‖ := by
  have h := norm_sub_le f (filledCylinderLowSource hα hα1 f)
  have hn := norm_filledCylinderLowSource_le hα hα1 f
  unfold filledCylinderHighSource
  linarith only [h,hn]

theorem filledCylinderSource_low_add_high {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) : filledCylinderLowSource hα hα1 f+filledCylinderHighSource hα hα1 f=f := by
  unfold filledCylinderHighSource
  abel

theorem filledCylinderHighSource_fourierCoeff {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (f : FilledCylinderSource a α) (t : Ici a) (m : ℤ) :
    fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values (filledCylinderHighSource hα hα1 f) (t,θ) : ℂ)) m=
      if m=0 ∨ m=1 ∨ m= -1 then 0 else
        fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values f (t,θ) : ℂ)) m := by
  have he : (fun θ : AddCircle (2*Real.pi) => (values (filledCylinderHighSource hα hα1 f) (t,θ) : ℂ))=
      (fun θ => (circleHighPart (2*Real.pi) (fun φ => values f (t,φ)) θ : ℂ)) := by
    funext θ
    rw [filledCylinderHighSource_values]
  rw [he]
  exact fourierCoeff_circleHighPart (2*Real.pi) ((values f).continuous.comp (continuous_const.prodMk continuous_id)) m

theorem filledCylinderPhysicalSource_decomposition {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (δ : ℝ) (f : FilledCylinderSource a α)
    (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    filledCylinderPhysicalSource δ f t θ=
      filledCylinderPhysicalMeanSource hα δ f t+
      filledCylinderModeSource hα δ f false 1 t*filledCircleWeight false 1 θ+
      filledCylinderModeSource hα δ f true 1 t*filledCircleWeight true 1 θ+
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t θ := by
  have h := congrArg (fun z : FilledCylinderSource a α => values z (halfLineRetraction a t,θ))
    (filledCylinderSource_low_add_high hα hα1 f)
  change values (filledCylinderMeanSource hα f) (halfLineRetraction a t)*1+
    values (filledCylinderCoefficientSource hα f false 1) (halfLineRetraction a t)*filledCircleWeight false 1 θ+
    values (filledCylinderCoefficientSource hα f true 1) (halfLineRetraction a t)*filledCircleWeight true 1 θ+
    values (filledCylinderHighSource hα hα1 f) (halfLineRetraction a t,θ)=
      values f (halfLineRetraction a t,θ) at h
  unfold filledCylinderPhysicalSource filledCylinderPhysicalMeanSource filledCylinderModeSource filledZeroSourceExtension
  have hm := congrArg (fun z : ℝ => Real.exp (-δ*t)*z) h
  nlinarith only [hm]

end Steklov.Realization.Analytic
