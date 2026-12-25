module

public import SteklovLean.Realization.Analytic.FilledForcingWeightBounds
public import SteklovLean.Realization.Analytic.FilledPhysicalCutConormal

@[expose] public section

/-! Actual angular derivative and uniform O(R) first-derivative control of
the induced-metric conormal multiplier at the original physical scale. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledConormalMultiplier (d t R x : ℝ) : ℝ :=
  filledDoublingScale d t/filledDoublingScale d (t+R*Real.cos x/filledDoublingScale d t)

theorem filledConormalMultiplier_reading (d R θ0 : ℝ) (t : Ici (filledDoublingA d)) (x : ℝ) :
    filledConormalMultiplier d t.val R x=
      filledDoublingScale d t.val/filledDoublingScale d
        (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val,θ0)
          (x : AddCircle (2*Real.pi)) R).1 := by
  change filledDoublingScale d t.val/filledDoublingScale d
      (t.val+R*Real.cos x/filledDoublingScale d t.val)=
    filledDoublingScale d t.val/filledDoublingScale d
      (t.val+R*1*circleCosine (2*Real.pi) 1 (x : AddCircle (2*Real.pi))/filledDoublingScale d t.val)
  rw [circleFirstCosine_real,mul_one]

theorem filledConormalMultiplier_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t R x : ℝ) :
    HasDerivAt (filledConormalMultiplier d t R)
      (filledConormalMultiplier d t R x*Real.tanh (t+R*Real.cos x/filledDoublingScale d t)*
        (R/filledDoublingScale d t)*Real.sin x) x := by
  let y := t+R*Real.cos x/filledDoublingScale d t
  have hy := (((Real.hasDerivAt_cos x).const_mul R).div_const (filledDoublingScale d t)).const_add t
  have hs := (hasDerivAt_filledDoublingScale d y).comp x hy
  have hh := (hasDerivAt_const x (filledDoublingScale d t)).div hs
    (filledDoublingScale_pos_all hd0 hd y).ne'
  apply hh.congr_deriv
  dsimp only [filledConormalMultiplier,y,Function.comp_def]
  field_simp [(filledDoublingScale_pos_all hd0 hd (t+R*Real.cos x/filledDoublingScale d t)).ne']
  <;> ring

theorem filledConormalMultiplier_abs_le {d R : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0≤R) (hR1 : R≤1) (x : ℝ) :
    |filledConormalMultiplier d t.val R x|≤1+2*Real.exp 2 := by
  have he := filledPhysicalCutConormal_factor_error hd0 hd t 0 hR hR1 (x : AddCircle (2*Real.pi))
  rw [← filledConormalMultiplier_reading d R 0 t x] at he
  have ha := abs_add_le (filledConormalMultiplier d t.val R x-1) 1
  rw [sub_add_cancel,abs_one] at ha
  have hm := mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ)≤2*Real.exp 2)
  linarith

theorem filledConormalMultiplier_deriv_abs_le {d R : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (hR : 0≤R) (hR1 : R≤1) (x : ℝ) :
    |deriv (filledConormalMultiplier d t.val R) x|≤2*(1+2*Real.exp 2)*R := by
  rw [(filledConormalMultiplier_hasDerivAt hd0 hd t.val R x).deriv]
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hlo : 1/2≤filledDoublingScale d t.val :=
    (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have hr : |R/filledDoublingScale d t.val|≤2*R := by
    rw [abs_of_nonneg (div_nonneg hR hk.le)]
    apply (div_le_iff₀ hk).mpr
    nlinarith
  rw [abs_mul,abs_mul,abs_mul]
  have hb := mul_le_mul
    (mul_le_mul (mul_le_mul (filledConormalMultiplier_abs_le hd0 hd t hR hR1 x)
      (Real.abs_tanh_lt_one (t.val+R*Real.cos x/filledDoublingScale d t.val)).le (abs_nonneg _) (by positivity)) hr (abs_nonneg _) (by positivity))
    (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity)
  exact hb.trans_eq (by ring)

end Steklov.Realization.Analytic
