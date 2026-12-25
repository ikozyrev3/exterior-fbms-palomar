module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialKernel

@[expose] public section

/-! # Genuine second radial derivative of the Poisson kernel -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_63c5a770_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem hasDerivAt_circlePoissonDenominator (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x : ℝ => circlePoissonDenominator x θ)
      (-2 * circleCosine (2 * Real.pi) 1 θ + 2 * r) r := by
  unfold circlePoissonDenominator
  convert! ((hasDerivAt_const r (1 : ℝ)).sub
    (((hasDerivAt_id r).const_mul 2).mul_const (circleCosine (2 * Real.pi) 1 θ))).add
      ((hasDerivAt_id r).pow 2) using 1
  norm_num

theorem circlePoissonRadialKernel_simplified (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonRadialKernel r θ =
      (2 * circleCosine (2 * Real.pi) 1 θ * (1 + r^2) - 4 * r) /
        (circlePoissonDenominator r θ)^2 := by
  unfold circlePoissonRadialKernel
  congr 1
  unfold circlePoissonDenominator
  ring

def circlePoissonSecondRadialKernel (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ((4 * r * circleCosine (2 * Real.pi) 1 θ - 4) * (circlePoissonDenominator r θ)^2 -
    (2 * circleCosine (2 * Real.pi) 1 θ * (1 + r^2) - 4 * r) *
      (2 * circlePoissonDenominator r θ * (-2 * circleCosine (2 * Real.pi) 1 θ + 2 * r))) /
        ((circlePoissonDenominator r θ)^2)^2

theorem hasDerivAt_circlePoissonRadialKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x => circlePoissonRadialKernel x θ) (circlePoissonSecondRadialKernel r θ) r := by
  have hn : HasDerivAt (fun x : ℝ => 2 * circleCosine (2 * Real.pi) 1 θ * (1 + x^2) - 4 * x)
      (4 * r * circleCosine (2 * Real.pi) 1 θ - 4) r := by
    convert! (((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).pow 2)).const_mul
      (2 * circleCosine (2 * Real.pi) 1 θ)).sub ((hasDerivAt_id r).const_mul 4) using 1
    norm_num
    ring
  have hd := (hasDerivAt_circlePoissonDenominator r θ).pow 2
  simp_rw [circlePoissonRadialKernel_simplified]
  convert! hn.div hd (pow_ne_zero 2 (ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ))) using 1
  norm_num [circlePoissonSecondRadialKernel, Pi.pow_apply]

theorem continuousOn_circlePoissonSecondRadialKernel_joint :
    ContinuousOn (fun p : ℝ × AddCircle (2 * Real.pi) => circlePoissonSecondRadialKernel p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hc : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => circleCosine (2 * Real.pi) 1 p.2) :=
    (continuous_circleCosine (2 * Real.pi) 1).comp continuous_snd
  have hD := continuous_circlePoissonDenominator
  unfold circlePoissonSecondRadialKernel
  exact ((((continuous_const.mul continuous_fst).mul hc).sub continuous_const).mul (hD.pow 2) |>.sub
    (((continuous_const.mul hc).mul (continuous_const.add (continuous_fst.pow 2)) |>.sub
      (continuous_const.mul continuous_fst)).mul ((continuous_const.mul hD).mul
        ((continuous_const.mul hc).add (continuous_const.mul continuous_fst))))).continuousOn.div
          ((hD.pow 2).pow 2).continuousOn
          (fun p hp => pow_ne_zero _ (pow_ne_zero _ (ne_of_gt
            (circlePoissonDenominator_pos hp.1.1.le hp.1.2 p.2))))

end Steklov.Realization.Analytic.Holder
