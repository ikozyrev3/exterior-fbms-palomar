module

public import SteklovLean.Realization.Analytic.FilledFullGreenKernel
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! Source-variable measurability and the genuine product-measure null
radial slice. Fourier/logarithmic statements therefore hold almost everywhere
without inventing a diagonal value for the classical Green function. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory

theorem continuous_filledZeroGreen_source (c d a t : ℝ) :
    Continuous (fun s : ℝ => filledZeroGreen c d a t s) := by
  have hz : Continuous zeroField := continuous_iff_continuousAt.mpr
    (fun s => (hasDerivAt_zeroField s).continuousAt)
  have hr : Continuous (filledRadialField c d a) := continuous_iff_continuousAt.mpr
    (fun s => (hasDerivAt_filledRadialField c d a s).continuousAt)
  unfold filledZeroGreen
  fun_prop

theorem measurable_filledFullGreenKernel_source (c d a t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Measurable (fun p : ℝ×AddCircle (2*Real.pi) => filledFullGreenKernel c d a t p.1 θ p.2) := by
  have h0 : Continuous (fun p : ℝ×AddCircle (2*Real.pi) => filledZeroGreen c d a t p.1) :=
    (continuous_filledZeroGreen_source c d a t).comp continuous_fst
  have h1 : Continuous (fun p : ℝ×AddCircle (2*Real.pi) => filledFirstGreen c a t p.1) :=
    ((continuous_filledFirstGreen c a t).congr (fun s => filledFirstGreen_symm c a s t)).comp continuous_fst
  have hH (n : ℕ) : Continuous (fun p : ℝ×AddCircle (2*Real.pi) =>
      filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
        circleCosine (2*Real.pi) (n+2) (θ-p.2)) :=
    (((continuous_filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t).congr
      (fun s => filledHigherGreen_symm _ _ _ _ s t)).comp continuous_fst).mul
      ((continuous_circleCosine _ _).comp (continuous_const.sub continuous_snd))
  have hsum : Measurable (fun p : ℝ×AddCircle (2*Real.pi) =>
      ∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
        circleCosine (2*Real.pi) (n+2) (θ-p.2)) :=
    Measurable.tsum (fun n => (hH n).measurable)
  unfold filledFullGreenKernel
  exact ((h0.measurable.add ((measurable_const.mul h1.measurable).mul
    (((continuous_circleCosine _ _).comp (continuous_const.sub continuous_snd)).measurable))).add
      (measurable_const.mul hsum)).div_const _


theorem cylinder_radial_slice_null_length (t : ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi))))
      {p : ℝ×AddCircle (2*Real.pi) | p.1=t}=0 := by
  have he : {p : ℝ×AddCircle (2*Real.pi) | p.1=t}=
      ({t} : Set ℝ)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))) := by ext p; simp
  rw [he,Measure.prod_prod]
  simp

theorem ae_cylinder_radial_ne_length (t : ℝ) :
    ∀ᵐ p : ℝ×AddCircle (2*Real.pi) ∂(volume : Measure ℝ).prod volume, p.1≠t := by
  apply ae_iff.mpr
  simpa only [not_not] using cylinder_radial_slice_null_length t


end Steklov.Realization.Analytic
