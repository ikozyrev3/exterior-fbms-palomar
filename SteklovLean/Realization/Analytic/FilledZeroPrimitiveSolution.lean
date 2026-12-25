module

public import SteklovLean.Realization.Analytic.FilledZeroGreenBranches

@[expose] public section

/-! A genuine classical zero-mode Robin solution expressed using finite
primitives. The free scalar J is the eventual tail normalization; boundedness
and identification with the previously constructed candidate are not assumed. -/
open scoped ContDiff
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledZeroPrimitiveSolution (c d t₀ J : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (zeroField t*(∫ s in t₀..t, filledRadialField c d t₀ s*q s)+
    filledRadialField c d t₀ t*(J-∫ s in t₀..t, zeroField s*q s))/d

def filledZeroPrimitiveDerivative (c d t₀ J : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (neckPotential t*(∫ s in t₀..t, filledRadialField c d t₀ s*q s)+
    filledRadialDerivative c d t₀ t*(J-∫ s in t₀..t, zeroField s*q s))/d

theorem filled_primitive_derivative {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x => ∫ s in a..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem continuous_filledRadialField (c d t₀ : ℝ) :
    Continuous (filledRadialField c d t₀) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_filledRadialField c d t₀ t).continuousAt)

theorem continuous_filledZeroField : Continuous zeroField :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_zeroField t).continuousAt)

theorem hasDerivAt_filledZeroPrimitiveSolution (c d t₀ J : ℝ) {q : ℝ → ℝ}
    (hq : Continuous q) (t : ℝ) :
    HasDerivAt (filledZeroPrimitiveSolution c d t₀ J q)
      (filledZeroPrimitiveDerivative c d t₀ J q t) t := by
  have hP := filled_primitive_derivative ((continuous_filledRadialField c d t₀).mul hq) t₀ t
  have hQ := (filled_primitive_derivative (continuous_filledZeroField.mul hq) t₀ t).const_sub J
  apply ((((hasDerivAt_zeroField t).mul hP).add
    ((hasDerivAt_filledRadialField c d t₀ t).mul hQ)).div_const d).congr_deriv
  unfold filledZeroPrimitiveDerivative
  simp only [Pi.mul_apply]
  ring

theorem hasDerivAt_filledZeroPrimitiveDerivative {d : ℝ} (hd : d≠0) (c t₀ J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (filledZeroPrimitiveDerivative c d t₀ J q)
      (q t-2*neckPotential t*filledZeroPrimitiveSolution c d t₀ J q t) t := by
  have hP := filled_primitive_derivative ((continuous_filledRadialField c d t₀).mul hq) t₀ t
  have hQ := (filled_primitive_derivative (continuous_filledZeroField.mul hq) t₀ t).const_sub J
  apply ((((hasDerivAt_neckPotential t).mul hP).add
    ((hasDerivAt_filledRadialDerivative c d t₀ t).mul hQ)).div_const d).congr_deriv
  unfold filledZeroPrimitiveSolution
  simp only [Pi.mul_apply]
  field_simp [hd]
  have hw := filledRadialField_wronskian c d t₀ t
  nlinarith only [congrArg (fun x : ℝ => x*q t) hw]

theorem zeroJacobi_filledZeroPrimitiveSolution {d : ℝ} (hd : d≠0) (c t₀ J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    zeroJacobi (filledZeroPrimitiveSolution c d t₀ J q) t=q t := by
  have he : deriv (filledZeroPrimitiveSolution c d t₀ J q)=filledZeroPrimitiveDerivative c d t₀ J q :=
    funext (fun x => (hasDerivAt_filledZeroPrimitiveSolution c d t₀ J hq x).deriv)
  rw [zeroJacobi,he,(hasDerivAt_filledZeroPrimitiveDerivative hd c t₀ J hq t).deriv]
  ring

theorem filledZeroPrimitiveSolution_robin {c d t₀ : ℝ} (hw : zeroField t₀=c)
    (hd : d=1-2*c^2) (J : ℝ) {q : ℝ → ℝ} (hq : Continuous q) :
    deriv (filledZeroPrimitiveSolution c d t₀ J q) t₀-
      c*filledZeroPrimitiveSolution c d t₀ J q t₀=0 := by
  rw [(hasDerivAt_filledZeroPrimitiveSolution c d t₀ J hq t₀).deriv]
  unfold filledZeroPrimitiveSolution filledZeroPrimitiveDerivative
  simp only [intervalIntegral.integral_same,mul_zero,zero_add,sub_zero]
  have h := filledRadialField_robin hw hd
  calc
    _ = (filledRadialDerivative c d t₀ t₀-c*filledRadialField c d t₀ t₀)*J/d := by ring
    _ = 0 := by rw [h]; simp

theorem contDiff_two_filledZeroPrimitiveSolution {d : ℝ} (hd : d≠0) (c t₀ J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) :
    ContDiff ℝ 2 (filledZeroPrimitiveSolution c d t₀ J q) := by
  have he : deriv (filledZeroPrimitiveSolution c d t₀ J q)=filledZeroPrimitiveDerivative c d t₀ J q :=
    funext (fun x => (hasDerivAt_filledZeroPrimitiveSolution c d t₀ J hq x).deriv)
  have hdd : deriv (filledZeroPrimitiveDerivative c d t₀ J q)=
      fun x => q x-2*neckPotential x*filledZeroPrimitiveSolution c d t₀ J q x :=
    funext (fun x => (hasDerivAt_filledZeroPrimitiveDerivative hd c t₀ J hq x).deriv)
  have hu : Continuous (filledZeroPrimitiveSolution c d t₀ J q) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_filledZeroPrimitiveSolution c d t₀ J hq x).continuousAt)
  have hv : Continuous neckPotential :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_neckPotential x).continuousAt)
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_filledZeroPrimitiveSolution c d t₀ J hq x).differentiableAt,by simp,?_⟩
  rw [he,contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_filledZeroPrimitiveDerivative hd c t₀ J hq x).differentiableAt,?_⟩
  rw [hdd]
  exact hq.sub ((continuous_const.mul hv).mul hu)

end Steklov.Realization.Analytic
