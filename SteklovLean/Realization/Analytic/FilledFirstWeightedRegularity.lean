module

public import SteklovLean.Realization.Analytic.FilledFirstDerivativeBounds

@[expose] public section

/-! Genuine first-mode weighted jets, with every weight product term and
uniform size and Lipschitz bounds on the closed end. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

def filledFirstWeightedValue (c δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*filledFirstPotential c a q t

def filledFirstWeightedFirst (c δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*filledFirstPotentialDerivative c a q t

def filledFirstWeightedSecond (c δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*(q t+(1-2*neckPotential t)*filledFirstPotential c a q t)

def filledFirstWeightedJetFirst (c δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  δ*filledFirstWeightedValue c δ a q t+filledFirstWeightedFirst c δ a q t

def filledFirstWeightedJetSecond (c δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  δ*filledFirstWeightedJetFirst c δ a q t+
    δ*filledFirstWeightedFirst c δ a q t+filledFirstWeightedSecond c δ a q t

theorem hasDerivWithinAt_filledFirstWeightedValue {c δ A a t : ℝ}
    (hδ : 0≤δ) (hA : 0≤A) (ht : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledFirstWeightedValue c δ a q)
      (filledFirstWeightedJetFirst c δ a q t) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  apply (he.mul (hasDerivWithinAt_filledFirstPotential hδ hA ht hq hdecay)).congr_deriv
  unfold filledFirstWeightedJetFirst filledFirstWeightedValue filledFirstWeightedFirst
  simp only [Function.comp_def]
  ring

theorem hasDerivWithinAt_filledFirstWeightedFirst {c δ A a t : ℝ}
    (hn : filledFirstDenominator c a≠0) (hδ : 0≤δ) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledFirstWeightedFirst c δ a q)
      (δ*filledFirstWeightedFirst c δ a q t+filledFirstWeightedSecond c δ a q t) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  apply (he.mul (hasDerivWithinAt_filledFirstPotentialDerivative hn hδ hA ht hq hdecay)).congr_deriv
  unfold filledFirstWeightedFirst filledFirstWeightedSecond
  simp only [Function.comp_def]
  ring

theorem hasDerivWithinAt_filledFirstWeightedJetFirst {c δ A a t : ℝ}
    (hn : filledFirstDenominator c a≠0) (hδ : 0≤δ) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledFirstWeightedJetFirst c δ a q)
      (filledFirstWeightedJetSecond c δ a q t) (Ici a) t := by
  apply (((hasDerivWithinAt_filledFirstWeightedValue hδ hA ht hq hdecay).const_mul δ).add
    (hasDerivWithinAt_filledFirstWeightedFirst hn hδ hA ht hq hdecay)).congr_deriv
  unfold filledFirstWeightedJetSecond
  ring

theorem filledFirstWeighted_raw_size_bound {c δ A a t : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledFirstWeightedValue c δ a q t|+|filledFirstWeightedFirst c δ a q t|+
      |filledFirstWeightedSecond c δ a q t|≤(2+5*filledFirstSizeConstant δ)*A := by
  have hn := (filledFirstDenominator_pos (by linarith : 0<c) hw).ne'
  have h := filledFirstPotential_C2_weighted_bound hc ha hw hδ hδ1 hA ht hq hdecay
  rw [(hasDerivWithinAt_filledFirstPotential hδ hA ht hq hdecay).derivWithin (uniqueDiffOn_Ici a t ht),
    (hasDerivWithinAt_filledFirstPotentialDerivative hn hδ hA ht hq hdecay).derivWithin (uniqueDiffOn_Ici a t ht)] at h
  simp only [filledFirstWeightedValue,filledFirstWeightedFirst,filledFirstWeightedSecond,
    abs_mul,abs_of_pos (Real.exp_pos (δ*t))]
  nlinarith only [h]

theorem filledFirstWeighted_derivative_bounds {c δ A a t : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledFirstWeightedJetFirst c δ a q t|≤(2+5*filledFirstSizeConstant δ)*A ∧
    |δ*filledFirstWeightedFirst c δ a q t+filledFirstWeightedSecond c δ a q t|≤
      (2+5*filledFirstSizeConstant δ)*A := by
  have hs := filledFirstWeighted_raw_size_bound hc ha hw hδ hδ1 hA ht hq hdecay
  have hm0 := mul_le_mul_of_nonneg_right hδ1.le (abs_nonneg (filledFirstWeightedValue c δ a q t))
  have hm1 := mul_le_mul_of_nonneg_right hδ1.le (abs_nonneg (filledFirstWeightedFirst c δ a q t))
  have ht0 := abs_add_le (δ*filledFirstWeightedValue c δ a q t) (filledFirstWeightedFirst c δ a q t)
  have ht1 := abs_add_le (δ*filledFirstWeightedFirst c δ a q t) (filledFirstWeightedSecond c δ a q t)
  simp only [abs_mul,abs_of_nonneg hδ] at ht0 ht1
  unfold filledFirstWeightedJetFirst
  constructor
  · nlinarith only [hs,hm0,ht0,abs_nonneg (filledFirstWeightedSecond c δ a q t)]
  · nlinarith only [hs,hm1,ht1,abs_nonneg (filledFirstWeightedValue c δ a q t)]

theorem filledFirstWeightedJet_C2_size_bound {c δ A a t : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledFirstWeightedValue c δ a q t|+|filledFirstWeightedJetFirst c δ a q t|+
      |filledFirstWeightedJetSecond c δ a q t|≤(6+15*filledFirstSizeConstant δ)*A := by
  have hs := filledFirstWeighted_raw_size_bound hc ha hw hδ hδ1 hA ht hq hdecay
  have hm0 := mul_le_mul_of_nonneg_right hδ1.le (abs_nonneg (filledFirstWeightedValue c δ a q t))
  have hm1 := mul_le_mul_of_nonneg_right hδ1.le (abs_nonneg (filledFirstWeightedFirst c δ a q t))
  have hmJ := mul_le_mul_of_nonneg_right hδ1.le (abs_nonneg (filledFirstWeightedJetFirst c δ a q t))
  have ht0 := abs_add_le (δ*filledFirstWeightedValue c δ a q t) (filledFirstWeightedFirst c δ a q t)
  have ht1 := abs_add_le (δ*filledFirstWeightedJetFirst c δ a q t)
    (δ*filledFirstWeightedFirst c δ a q t+filledFirstWeightedSecond c δ a q t)
  have ht2 := abs_add_le (δ*filledFirstWeightedFirst c δ a q t) (filledFirstWeightedSecond c δ a q t)
  simp only [abs_mul,abs_of_nonneg hδ] at ht0 ht1 ht2
  change |δ*filledFirstWeightedValue c δ a q t+filledFirstWeightedFirst c δ a q t|≤_ at ht0
  have he := show |filledFirstWeightedJetFirst c δ a q t|≤
      |filledFirstWeightedValue c δ a q t|+|filledFirstWeightedFirst c δ a q t| by
    unfold filledFirstWeightedJetFirst
    nlinarith only [ht0,hm0]
  unfold filledFirstWeightedJetSecond
  have hsum : δ*filledFirstWeightedJetFirst c δ a q t+δ*filledFirstWeightedFirst c δ a q t+
      filledFirstWeightedSecond c δ a q t=δ*filledFirstWeightedJetFirst c δ a q t+
        (δ*filledFirstWeightedFirst c δ a q t+filledFirstWeightedSecond c δ a q t) := by ring
  rw [hsum]
  nlinarith only [hs,hmJ,hm1,ht1,ht2,he,abs_nonneg (filledFirstWeightedSecond c δ a q t)]

theorem filledFirstWeightedValue_lipschitzOn {c δ A a : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    LipschitzOnWith ⟨(2+5*filledFirstSizeConstant δ)*A,by
      positivity [filledFirstSizeConstant_nonneg hδ1]⟩ (filledFirstWeightedValue c δ a q) (Ici a) := by
  apply (convex_Ici a).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun t ht => (hasDerivWithinAt_filledFirstWeightedValue hδ hA ht hq hdecay).hasFDerivWithinAt)
  intro t ht
  change ‖ContinuousLinearMap.toSpanSingleton ℝ (filledFirstWeightedJetFirst c δ a q t)‖≤_
  simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using
    (filledFirstWeighted_derivative_bounds hc ha hw hδ hδ1 hA ht hq hdecay).1

theorem filledFirstWeightedFirst_lipschitzOn {c δ A a : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    LipschitzOnWith ⟨(2+5*filledFirstSizeConstant δ)*A,by
      positivity [filledFirstSizeConstant_nonneg hδ1]⟩ (filledFirstWeightedFirst c δ a q) (Ici a) := by
  have hn := (filledFirstDenominator_pos (by linarith : 0<c) hw).ne'
  apply (convex_Ici a).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun t ht => (hasDerivWithinAt_filledFirstWeightedFirst hn hδ hA ht hq hdecay).hasFDerivWithinAt)
  intro t ht
  change ‖ContinuousLinearMap.toSpanSingleton ℝ
    (δ*filledFirstWeightedFirst c δ a q t+filledFirstWeightedSecond c δ a q t)‖≤_
  simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using
    (filledFirstWeighted_derivative_bounds hc ha hw hδ hδ1 hA ht hq hdecay).2


end Steklov.Realization.Analytic
