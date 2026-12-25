module

public import SteklovLean.Realization.Analytic.FilledDoublingCollarLogRadius

@[expose] public section

/-! Uniform geometric energy bounds for actual inverse-radius collar coefficients. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem radial_log_energy_bound (l z v w : ℝ) (he : v^2+w^2=l^2) :
    (2*l*v+2*z*w)^2≤4*(l^2+z^2)^2 := by
  have hc : (l*v+z*w)^2≤(l^2+z^2)*(v^2+w^2) := by
    nlinarith only [sq_nonneg (l*w-z*v)]
  rw [he] at hc
  nlinarith only [hc,mul_nonneg (sq_nonneg z) (add_nonneg (sq_nonneg l) (sq_nonneg z))]

theorem filledDoublingRadiusSqFirst_sq_le (d t : ℝ) :
    (filledDoublingRadiusSqFirst d t)^2≤4*(filledDoublingRadiusSq d t)^2 := by
  have he : (filledDoublingWaist d*Real.sinh t)^2+(filledDoublingWaist d)^2=
      (filledDoublingScale d t)^2 := by
    have h := congrArg (fun x : ℝ => (filledDoublingWaist d)^2*x) (Real.cosh_sq_sub_sinh_sq t)
    change _=(filledDoublingWaist d*Real.cosh t)^2
    nlinarith only [h]
  have h := radial_log_energy_bound (filledDoublingScale d t) (filledDoublingHeight d t)
    (filledDoublingWaist d*Real.sinh t) (filledDoublingWaist d) he
  have hfirst : filledDoublingRadiusSqFirst d t=
      2*filledDoublingScale d t*(filledDoublingWaist d*Real.sinh t)+
        2*filledDoublingHeight d t*filledDoublingWaist d := by
    unfold filledDoublingRadiusSqFirst filledDoublingScale filledDoublingWaist
    ring
  rw [hfirst]
  exact h

theorem filledDoublingRadiusSqSecond_eq_scale (d t : ℝ) :
    filledDoublingRadiusSqSecond d t=4*(filledDoublingScale d t)^2 := by
  have h := congrArg (fun x : ℝ => (filledDoublingWaist d)^2*x) (Real.cosh_sq_sub_sinh_sq t)
  unfold filledDoublingRadiusSqSecond
  change _=4*(filledDoublingWaist d*Real.cosh t)^2
  nlinarith only [h]

theorem abs_filledDoublingRadiusSqFirst_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    |filledDoublingRadiusSqFirst d t|≤2*filledDoublingRadiusSq d t := by
  have hs := filledDoublingRadiusSq_pos hd0 hd t
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*filledDoublingRadiusSq d t)).mp
  rw [sq_abs]
  nlinarith only [filledDoublingRadiusSqFirst_sq_le d t]

theorem abs_filledDoublingLogRadiusFirst_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    |filledDoublingLogRadiusFirst d t|≤1 := by
  unfold filledDoublingLogRadiusFirst
  rw [abs_div,abs_of_pos (mul_pos (by norm_num : (0 : ℝ)<2) (filledDoublingRadiusSq_pos hd0 hd t))]
  exact (div_le_one (mul_pos (by norm_num : (0 : ℝ)<2) (filledDoublingRadiusSq_pos hd0 hd t))).mpr
    (abs_filledDoublingRadiusSqFirst_le hd0 hd t)

theorem abs_filledDoublingLogRadiusSecond_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    |filledDoublingLogRadiusSecond d t|≤2 := by
  have hs := filledDoublingRadiusSq_pos hd0 hd t
  have hscale : (filledDoublingScale d t)^2≤filledDoublingRadiusSq d t := by
    unfold filledDoublingRadiusSq
    linarith [sq_nonneg (filledDoublingHeight d t)]
  have ha0 : 0≤filledDoublingRadiusSqSecond d t/(2*filledDoublingRadiusSq d t) := by
    rw [filledDoublingRadiusSqSecond_eq_scale]
    positivity
  have ha : filledDoublingRadiusSqSecond d t/(2*filledDoublingRadiusSq d t)≤2 := by
    apply (div_le_iff₀ (by positivity : 0<2*filledDoublingRadiusSq d t)).mpr
    rw [filledDoublingRadiusSqSecond_eq_scale]
    linarith
  have hb0 : 0≤(filledDoublingRadiusSqFirst d t)^2/(2*(filledDoublingRadiusSq d t)^2) := by positivity
  have hb : (filledDoublingRadiusSqFirst d t)^2/(2*(filledDoublingRadiusSq d t)^2)≤2 := by
    apply (div_le_iff₀ (by positivity : 0<2*(filledDoublingRadiusSq d t)^2)).mpr
    nlinarith only [filledDoublingRadiusSqFirst_sq_le d t]
  unfold filledDoublingLogRadiusSecond
  rw [abs_le]
  constructor <;> linarith


end Steklov.Realization.Analytic
