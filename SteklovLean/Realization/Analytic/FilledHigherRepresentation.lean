module

public import SteklovLean.Realization.Analytic.FilledHigherConvolution
public import SteklovLean.Realization.Analytic.FilledHigherPrimitiveSolution

@[expose] public section

/-! Exact finite-primitive representation of the actual higher Green integral.
The two necessary half-line integrability obligations are explicit. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

theorem filledHigherPotential_eq_primitive {k c d a t : ℝ} (htt : a≤t) {q : ℝ → ℝ}
    (hG : IntegrableOn (fun s => filledHigherGreen k c d a t s*q s) (Ioi a))
    (hY : IntegrableOn (fun s => filledModeDecaying k a s*q s) (Ioi a)) :
    filledHigherPotential k c d a q t=
      filledHigherPrimitiveSolution k c d a (∫ s : ℝ in Ioi a, filledModeDecaying k a s*q s) q t := by
  have hsplit := intervalIntegral.integral_interval_add_Ioi hG (hG.mono_set (Ioi_subset_Ioi htt))
  have hfinite : (∫ s in a..t, filledHigherGreen k c d a t s*q s)=
      (-filledModeDecaying k a t/(2*k*(k^2-1)))*(∫ s in a..t, filledModeRobin k c d a s*q s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s∈Icc a t := by simpa only [uIcc_of_le htt] using hs
    dsimp only
    rw [filledHigherGreen_eq_right hs'.2]
    unfold filledHigherGreenRight
    ring
  have htail : (∫ s : ℝ in Ioi t, filledHigherGreen k c d a t s*q s)=
      (-filledModeRobin k c d a t/(2*k*(k^2-1)))*(∫ s : ℝ in Ioi t, filledModeDecaying k a s*q s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [filledHigherGreen_eq_left hs.le]
    unfold filledHigherGreenLeft
    ring
  have hYsplit := intervalIntegral.integral_interval_add_Ioi hY (hY.mono_set (Ioi_subset_Ioi htt))
  have hYtail : (∫ s : ℝ in Ioi t, filledModeDecaying k a s*q s)=
      (∫ s : ℝ in Ioi a, filledModeDecaying k a s*q s)-
        ∫ s in a..t, filledModeDecaying k a s*q s := by linarith only [hYsplit]
  unfold filledHigherPotential
  rw [← hsplit,hfinite,htail,hYtail]
  unfold filledHigherPrimitiveSolution
  ring

theorem integrable_filledModeDecaying_source {k δ A a : ℝ}
    (hk : 2≤k) (hδ : 0≤δ) (hA : 0≤A) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    IntegrableOn (fun s => filledModeDecaying k a s*q s) (Ioi a) := by
  have hk0 : 0≤k := by linarith
  have hb : -(k+δ)<0 := by linarith
  have hi := (integrableOn_exp_mul_Ioi hb a).const_mul ((k+1)*A*Real.exp (k*a))
  apply hi.mono' ((continuous_filledModeDecaying k a).mul hq).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  have h := mul_le_mul (abs_filledModeDecaying_bound (show 1≤k by linarith) a s) (hdecay s hs.le)
    (abs_nonneg _) (by positivity : 0≤(k+1)*Real.exp (-k*(s-a)))
  have he : Real.exp (-k*(s-a))*Real.exp (-δ*s)=Real.exp (k*a)*Real.exp (-(k+δ)*s) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  refine h.trans_eq ?_
  nlinarith only [congrArg (fun z : ℝ => ((k+1)*A)*z) he]

theorem filledHigherPotential_eq_primitive_of_decay {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
    (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    filledHigherPotential k c d a q t=
      filledHigherPrimitiveSolution k c d a (∫ s : ℝ in Ioi a, filledModeDecaying k a s*q s) q t :=
  filledHigherPotential_eq_primitive htt
    (filledHigherPotential_weighted_bound hk hc hd hδ hδk hA htt hq hdecay).1
    (integrable_filledModeDecaying_source hk hδ hA hq hdecay)


theorem hasDerivWithinAt_filledHigherPotential_robin {k c d δ A a : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledHigherPotential k c d a q)
      (c*filledHigherPotential k c d a q a) (Ici a) a := by
  let J := ∫ s : ℝ in Ioi a, filledModeDecaying k a s*q s
  apply ((hasDerivAt_filledHigherPrimitiveSolution k c d a J hq a).hasDerivWithinAt.congr
    (fun r hr => filledHigherPotential_eq_primitive_of_decay hk hc hd hδ hδk hA hr hq hdecay)
    (filledHigherPotential_eq_primitive_of_decay hk hc hd hδ hδk hA le_rfl hq hdecay)).congr_deriv
  rw [filledHigherPotential_eq_primitive_of_decay hk hc hd hδ hδk hA le_rfl hq hdecay]
  have hr := filledHigherPrimitiveSolution_robin hk hc hd hw hcritical J hq
  rw [(hasDerivAt_filledHigherPrimitiveSolution k c d a J hq a).deriv] at hr
  linarith only [hr]

end Steklov.Realization.Analytic
