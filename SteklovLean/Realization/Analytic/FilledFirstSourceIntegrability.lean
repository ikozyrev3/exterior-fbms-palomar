module

public import SteklovLean.Realization.Analytic.FilledFirstGreenIntegral

@[expose] public section

/-! Actual first-mode source integrability, derived from exponential decay. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

theorem abs_firstField_le_two_exp (t : ℝ) : |firstField t|≤2*Real.exp (-t) := by
  rw [abs_of_pos (firstField_pos t)]
  have hc : Real.exp t≤2*Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have he : Real.exp t*Real.exp (-t)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold firstField
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (Real.cosh_pos t)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hc (Real.exp_pos (-t)).le,he]

theorem integrable_firstField_source {δ A a : ℝ} (hδ : 0≤δ) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    IntegrableOn (fun s => firstField s*q s) (Ioi a) := by
  have hi := (integrableOn_exp_mul_Ioi (show -(1+δ)<0 by linarith) a).const_mul (2*A)
  apply hi.mono' (continuous_filledFirstDecaying.mul hq).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  have h := mul_le_mul (abs_firstField_le_two_exp s) (hdecay s hs.le) (abs_nonneg _)
    (by positivity : 0≤2*Real.exp (-s))
  have he : Real.exp (-s)*Real.exp (-δ*s)=Real.exp (-(1+δ)*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine h.trans_eq ?_
  nlinarith only [congrArg (fun z : ℝ => (2*A)*z) he]

theorem integrable_filledFirstGreen_source {c δ A a t : ℝ} (hδ : 0≤δ) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    IntegrableOn (fun s => filledFirstGreen c a t s*q s) (Ioi a) := by
  let b := max a t
  have hab : a≤b := le_max_left _ _
  have hcont : Continuous (fun s => filledFirstGreen c a t s*q s) :=
    ((continuous_filledFirstGreen c a t).congr (fun s => filledFirstGreen_symm c a s t)).mul hq
  have hfinite : IntegrableOn (fun s => filledFirstGreen c a t s*q s) (Ioc a b) :=
    (hcont.intervalIntegrable a b).1
  have hY := (integrable_firstField_source hδ hA hq hdecay).mono_set (Ioi_subset_Ioi hab)
  have htail : IntegrableOn (fun s => filledFirstGreen c a t s*q s) (Ioi b) := by
    have hi : IntegrableOn (fun s => (-filledFirstRobin c a t/filledFirstDenominator c a)*(firstField s*q s)) (Ioi b) :=
      hY.const_mul _
    apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
    intro s hs
    dsimp only
    rw [filledFirstGreen_eq_left ((le_max_right a t).trans hs.le)]
    unfold filledFirstGreenLeft
    ring
  rw [← Ioc_union_Ioi_eq_Ioi hab]
  exact hfinite.union htail

theorem filledFirstPotential_eq_primitive_of_decay {c δ A a t : ℝ}
    (hδ : 0≤δ) (hA : 0≤A) (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    filledFirstPotential c a q t=
      filledFirstPrimitiveSolution c a (∫ s : ℝ in Ioi a, firstField s*q s) q t :=
  filledFirstPotential_eq_primitive htt (integrable_filledFirstGreen_source hδ hA hq hdecay)
    (integrable_firstField_source hδ hA hq hdecay)

end Steklov.Realization.Analytic
