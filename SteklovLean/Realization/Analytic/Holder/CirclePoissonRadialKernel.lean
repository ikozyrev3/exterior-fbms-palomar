module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonKernel
public import SteklovLean.Realization.Analytic.Holder.CircleProjection
import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # Actual radial derivative of the genuine circle Poisson kernel -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Complex
local instance localInstance_fa3a2d53_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonDenominator (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  1 - 2 * r * circleCosine (2 * Real.pi) 1 θ + r^2

theorem circlePoissonDenominator_eq_norm (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonDenominator r θ = ‖(fourier 1 θ : ℂ) - (r : ℂ)‖^2 := by
  have hu : ‖(fourier 1 θ : ℂ)‖ = 1 := by simp only [fourier_apply, Circle.norm_coe]
  have hsq := Complex.sq_norm (fourier 1 θ)
  rw [hu, one_pow] at hsq
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sub_zero] at *
  unfold circlePoissonDenominator circleCosine
  nlinarith

theorem circlePoissonDenominator_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) : 0 < circlePoissonDenominator r θ := by
  rw [circlePoissonDenominator_eq_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr (circlePoissonKernel_denominator_ne hr0 hr1 θ))

theorem circlePoissonKernel_rational (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonKernel r θ = (1 - r^2) / circlePoissonDenominator r θ := by
  unfold circlePoissonKernel poissonKernel
  simp only [sub_zero, fourier_apply, Circle.norm_coe, one_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [circlePoissonDenominator_eq_norm]
  rfl

def circlePoissonRadialKernel (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ((-2 * r) * circlePoissonDenominator r θ -
    (1 - r^2) * (-2 * circleCosine (2 * Real.pi) 1 θ + 2 * r)) /
    (circlePoissonDenominator r θ)^2

theorem hasDerivAt_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x => circlePoissonKernel x θ) (circlePoissonRadialKernel r θ) r := by
  have hn : HasDerivAt (fun x : ℝ => 1 - x^2) (-2 * r) r := by
    convert! (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2) using 1
    norm_num
  have hd : HasDerivAt (fun x : ℝ => circlePoissonDenominator x θ)
      (-2 * circleCosine (2 * Real.pi) 1 θ + 2 * r) r := by
    unfold circlePoissonDenominator
    convert! ((hasDerivAt_const r (1 : ℝ)).sub
      (((hasDerivAt_id r).const_mul 2).mul_const (circleCosine (2 * Real.pi) 1 θ))).add
        ((hasDerivAt_id r).pow 2) using 1
    norm_num
  simp_rw [circlePoissonKernel_rational]
  exact hn.div hd (ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ))

theorem continuous_circlePoissonDenominator :
    Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => circlePoissonDenominator p.1 p.2) := by
  unfold circlePoissonDenominator
  exact (continuous_const.sub ((continuous_const.mul continuous_fst).mul
    ((continuous_circleCosine (2 * Real.pi) 1).comp continuous_snd))).add (continuous_fst.pow 2)

theorem continuousOn_circlePoissonKernel_joint :
    ContinuousOn (fun p : ℝ × AddCircle (2 * Real.pi) => circlePoissonKernel p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  simp_rw [circlePoissonKernel_rational]
  exact (continuous_const.sub (continuous_fst.pow 2)).continuousOn.div
    continuous_circlePoissonDenominator.continuousOn
    (fun p hp => ne_of_gt (circlePoissonDenominator_pos hp.1.1.le hp.1.2 p.2))

theorem continuousOn_circlePoissonRadialKernel_joint :
    ContinuousOn (fun p : ℝ × AddCircle (2 * Real.pi) => circlePoissonRadialKernel p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hc : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => circleCosine (2 * Real.pi) 1 p.2) :=
    (continuous_circleCosine (2 * Real.pi) 1).comp continuous_snd
  unfold circlePoissonRadialKernel
  exact (((continuous_const.mul continuous_fst).mul continuous_circlePoissonDenominator).sub
    ((continuous_const.sub (continuous_fst.pow 2)).mul
      ((continuous_const.mul hc).add (continuous_const.mul continuous_fst)))).continuousOn.div
        (continuous_circlePoissonDenominator.pow 2).continuousOn
        (fun p hp => pow_ne_zero _ (ne_of_gt (circlePoissonDenominator_pos hp.1.1.le hp.1.2 p.2)))

end Steklov.Realization.Analytic.Holder
