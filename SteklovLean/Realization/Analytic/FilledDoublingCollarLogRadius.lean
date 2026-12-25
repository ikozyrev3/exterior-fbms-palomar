module

public import SteklovLean.Realization.Analytic.FilledDoublingNativeImmersion

@[expose] public section

/-! Actual Euclidean log radius and its first two derivative fields on the
translated article annulus. In the auxiliary collar Omega=exp(-log radius). -/
noncomputable section
open scoped RealInnerProductSpace
namespace Steklov.Realization.Analytic
open Neck

def filledDoublingHeight (d t : ℝ) : ℝ :=
  Real.sqrt (1-(filledDoublingC d)^2)+filledDoublingWaist d*(t-filledDoublingA d)

def filledDoublingRadiusSq (d t : ℝ) : ℝ :=
  (filledDoublingScale d t)^2+(filledDoublingHeight d t)^2

def filledDoublingRadiusSqFirst (d t : ℝ) : ℝ :=
  2*(filledDoublingWaist d)^2*Real.cosh t*Real.sinh t+2*filledDoublingWaist d*filledDoublingHeight d t

def filledDoublingRadiusSqSecond (d t : ℝ) : ℝ :=
  2*(filledDoublingWaist d)^2*((Real.cosh t)^2+(Real.sinh t)^2)+2*(filledDoublingWaist d)^2

theorem filledDoublingRadiusSq_pos {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    0<filledDoublingRadiusSq d t := by
  have hscale : 0<filledDoublingScale d t := mul_pos (filledDoublingWaist_pos hd0 hd) (Real.cosh_pos t)
  unfold filledDoublingRadiusSq
  nlinarith only [sq_pos_of_pos hscale,sq_nonneg (filledDoublingHeight d t)]

theorem filledDoublingNativeImmersion_norm_sq {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t θ : ℝ) :
    ‖(filledDoublingNativeImmersion hd0 hd).toFun (t,θ)‖^2=filledDoublingRadiusSq d t := by
  rw [filledDoublingNativeImmersion_toFun,← real_inner_self_eq_norm_sq,inner_neckEuclideanCoordinates]
  unfold filledDoublingAnnulus SteklovLean.CatenoidHarmonicEndData.dot3
    filledDoublingRadiusSq filledDoublingHeight
  dsimp only
  nlinarith only [congrArg (fun z : ℝ => (filledDoublingScale d t)^2*z) (Real.cos_sq_add_sin_sq θ)]

theorem filledDoublingHeight_hasDerivAt (d t : ℝ) :
    HasDerivAt (filledDoublingHeight d) (filledDoublingWaist d) t := by
  have h := (((hasDerivAt_id t).sub_const (filledDoublingA d)).const_mul (filledDoublingWaist d)).const_add
    (Real.sqrt (1-(filledDoublingC d)^2))
  convert! h using 1 <;> simp only [filledDoublingHeight,id_eq,mul_one]

theorem filledDoublingRadiusSq_hasDerivAt (d t : ℝ) :
    HasDerivAt (filledDoublingRadiusSq d) (filledDoublingRadiusSqFirst d t) t := by
  have h := (((Real.hasDerivAt_cosh t).const_mul (filledDoublingWaist d)).pow 2).add
    ((filledDoublingHeight_hasDerivAt d t).pow 2)
  exact h.congr_deriv (by
    simp only [filledDoublingRadiusSqFirst]
    norm_num
    ring)

theorem filledDoublingRadiusSqFirst_hasDerivAt (d t : ℝ) :
    HasDerivAt (filledDoublingRadiusSqFirst d) (filledDoublingRadiusSqSecond d t) t := by
  have h := (((Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_sinh t)).const_mul
    (2*(filledDoublingWaist d)^2)).add
      ((filledDoublingHeight_hasDerivAt d t).const_mul (2*filledDoublingWaist d))
  convert! h using 1
  · funext x
    simp only [filledDoublingRadiusSqFirst,Pi.mul_apply,Pi.add_apply]
    ring
  · unfold filledDoublingRadiusSqSecond
    ring

def filledDoublingLogRadius (d t : ℝ) : ℝ := Real.log (filledDoublingRadiusSq d t)/2

def filledDoublingLogRadiusFirst (d t : ℝ) : ℝ :=
  filledDoublingRadiusSqFirst d t/(2*filledDoublingRadiusSq d t)

def filledDoublingLogRadiusSecond (d t : ℝ) : ℝ :=
  filledDoublingRadiusSqSecond d t/(2*filledDoublingRadiusSq d t)-
    (filledDoublingRadiusSqFirst d t)^2/(2*(filledDoublingRadiusSq d t)^2)

theorem filledDoublingLogRadius_eq_native {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t θ : ℝ) :
    filledDoublingLogRadius d t=Real.log ‖(filledDoublingNativeImmersion hd0 hd).toFun (t,θ)‖ := by
  unfold filledDoublingLogRadius
  rw [← filledDoublingNativeImmersion_norm_sq hd0 hd t θ,Real.log_pow]
  ring

theorem filledDoublingLogRadius_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledDoublingLogRadius d) (filledDoublingLogRadiusFirst d t) t := by
  have h := ((filledDoublingRadiusSq_hasDerivAt d t).log
    (filledDoublingRadiusSq_pos hd0 hd t).ne').div_const 2
  exact h.congr_deriv (by unfold filledDoublingLogRadiusFirst; ring)

theorem filledDoublingLogRadiusFirst_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledDoublingLogRadiusFirst d) (filledDoublingLogRadiusSecond d t) t := by
  have h := (filledDoublingRadiusSqFirst_hasDerivAt d t).div
    ((filledDoublingRadiusSq_hasDerivAt d t).const_mul 2)
      (mul_ne_zero (by norm_num : (2 : ℝ)≠0) (filledDoublingRadiusSq_pos hd0 hd t).ne')
  exact h.congr_deriv (by
    unfold filledDoublingLogRadiusSecond
    field_simp
    <;> ring)

end Steklov.Realization.Analytic
