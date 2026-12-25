module

public import SteklovLean.Realization.Analytic.FilledDoublingCollarLogRadius

@[expose] public section

/-! Actual inverse Euclidean-radius collar factor and the physical boundary drift 2. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingCollarFactor_eq_native {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t θ : ℝ) :
    Real.exp (-filledDoublingLogRadius d t)=
      1/‖(filledDoublingNativeImmersion hd0 hd).toFun (t,θ)‖ := by
  have hs := filledDoublingRadiusSq_pos hd0 hd t
  have he := filledDoublingNativeImmersion_norm_sq hd0 hd t θ
  have hn : 0<‖(filledDoublingNativeImmersion hd0 hd).toFun (t,θ)‖ := by
    nlinarith only [hs,he,norm_nonneg ((filledDoublingNativeImmersion hd0 hd).toFun (t,θ))]
  rw [filledDoublingLogRadius_eq_native hd0 hd t θ,Real.exp_neg,Real.exp_log hn,one_div]

theorem filledDoublingRadiusSq_boundary {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    filledDoublingRadiusSq d (filledDoublingA d)=1 := by
  have hr : 0≤1-(filledDoublingC d)^2 := by rw [filledDoublingC_sq hd]; linarith [hd0.lower]
  unfold filledDoublingRadiusSq filledDoublingHeight
  rw [filledDoublingScale_boundary hd0 hd]
  simp only [sub_self,mul_zero,add_zero,Real.sq_sqrt hr]
  ring

theorem filledDoublingRadiusSqFirst_boundary {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    filledDoublingRadiusSqFirst d (filledDoublingA d)=2*filledDoublingC d := by
  have hc : filledDoublingWaist d*Real.cosh (filledDoublingA d)=filledDoublingC d :=
    filledDoublingScale_boundary hd0 hd
  have ht : Real.sinh (filledDoublingA d)=filledDoublingC d*Real.cosh (filledDoublingA d) := by
    apply (div_eq_iff (Real.cosh_pos _).ne').mp
    rw [← Real.tanh_eq_sinh_div_cosh]
    exact zeroField_filledDoublingA hd0 hd
  have hh : filledDoublingWaist d*Real.sinh (filledDoublingA d)=(filledDoublingC d)^2 := by
    rw [ht]
    calc
      _ = filledDoublingC d*(filledDoublingWaist d*Real.cosh (filledDoublingA d)) := by ring
      _ = _ := by rw [hc]; ring
  have hr : 0≤1-(filledDoublingC d)^2 := by rw [filledDoublingC_sq hd]; linarith [hd0.lower]
  have hs := Real.sq_sqrt hr
  unfold filledDoublingRadiusSqFirst filledDoublingHeight
  simp only [sub_self,mul_zero,add_zero]
  have he : 2*(filledDoublingWaist d)^2*Real.cosh (filledDoublingA d)*Real.sinh (filledDoublingA d)=
      2*(filledDoublingWaist d*Real.cosh (filledDoublingA d))*(filledDoublingWaist d*Real.sinh (filledDoublingA d)) := by ring
  rw [he,hc,hh,filledDoublingWaist]
  nlinarith only [congrArg (fun z : ℝ => 2*filledDoublingC d*z) hs]

theorem filledDoublingLogRadiusFirst_boundary {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    filledDoublingLogRadiusFirst d (filledDoublingA d)=filledDoublingC d := by
  unfold filledDoublingLogRadiusFirst
  rw [filledDoublingRadiusSqFirst_boundary hd0 hd,filledDoublingRadiusSq_boundary hd0 hd]
  ring


end Steklov.Realization.Analytic
