module

public import SteklovLean.Realization.Analytic.FilledZeroEndConstant
public import SteklovLean.Realization.Analytic.NeckZeroODE

@[expose] public section

/-! Literal zero-mode Green branches from TeX line 446. Derivatives, their
unit diagonal jump and the lower Robin condition are proved from actual fields.
This does not integrate the kernel against a general source. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledRadialDerivative (c d t₀ t : ℝ) : ℝ :=
  -d*sharpDerivative t+(2*c+d*t₀)*neckPotential t

theorem filledRadialField_basis (c d t₀ t : ℝ) :
    filledRadialField c d t₀ t = -d*sharpField t+(2*c+d*t₀)*zeroField t := by
  unfold filledRadialField sharpField zeroField
  ring

theorem hasDerivAt_filledRadialField (c d t₀ t : ℝ) :
    HasDerivAt (filledRadialField c d t₀) (filledRadialDerivative c d t₀ t) t := by
  have h := ((hasDerivAt_sharpField t).const_mul (-d)).add
    ((hasDerivAt_zeroField t).const_mul (2*c+d*t₀))
  have he : filledRadialField c d t₀ =
      fun t => -d*sharpField t+(2*c+d*t₀)*zeroField t :=
    funext (filledRadialField_basis c d t₀)
  rw [he]
  exact h

theorem filledRadialField_wronskian (c d t₀ t : ℝ) :
    filledRadialField c d t₀ t*neckPotential t-
      filledRadialDerivative c d t₀ t*zeroField t = d := by
  rw [filledRadialField_basis]
  unfold filledRadialDerivative
  have h := zero_wronskian t
  nlinarith only [congrArg (fun x : ℝ => d*x) h]

def filledZeroGreenLeft (c d t₀ s t : ℝ) : ℝ :=
  filledRadialField c d t₀ t*zeroField s/d

def filledZeroGreenRight (c d t₀ s t : ℝ) : ℝ :=
  filledRadialField c d t₀ s*zeroField t/d


theorem filledRadialField_robin {c d t₀ : ℝ} (hw : zeroField t₀=c)
    (hd : d=1-2*c^2) :
    filledRadialDerivative c d t₀ t₀-c*filledRadialField c d t₀ t₀=0 := by
  rw [filledRadialField_basis]
  unfold filledRadialDerivative sharpDerivative sharpField neckPotential
  change -d*(zeroField t₀+t₀*(1-zeroField t₀^2))+
    (2*c+d*t₀)*(1-zeroField t₀^2)-c*(-d*(t₀*zeroField t₀-1)+(2*c+d*t₀)*zeroField t₀)=0
  rw [hw,hd]
  ring


theorem hasDerivAt_filledRadialDerivative (c d t₀ t : ℝ) :
    HasDerivAt (filledRadialDerivative c d t₀)
      (-2*neckPotential t*filledRadialField c d t₀ t) t := by
  have h := ((hasDerivAt_sharpDerivative t).const_mul (-d)).add
    ((hasDerivAt_neckPotential t).const_mul (2*c+d*t₀))
  apply h.congr_deriv
  rw [filledRadialField_basis]
  ring


end Steklov.Realization.Analytic
