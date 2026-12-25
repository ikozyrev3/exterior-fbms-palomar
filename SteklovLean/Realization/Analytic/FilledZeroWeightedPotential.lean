module

public import SteklovLean.Realization.Analytic.FilledZeroFirstBound

@[expose] public section

/-! Derivative control of exp(delta*t)*sech^2(t)*u(t), the lower-order term
in the weighted second derivative equation on the closed end. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

def filledZeroWeightedPotential (c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*neckPotential t*filledZeroCandidate c d a q t

def filledZeroWeightedPotentialDerivative (c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (δ-2*zeroField t)*(Real.exp (δ*t)*neckPotential t)*filledZeroCandidate c d a q t+
    neckPotential t*(Real.exp (δ*t)*filledZeroCandidateDerivative c d a q t)

theorem hasDerivWithinAt_filledZeroWeightedPotential {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledZeroWeightedPotential c d δ a q)
      (filledZeroWeightedPotentialDerivative c d δ a q t) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  apply ((he.mul (hasDerivAt_neckPotential t).hasDerivWithinAt).mul
    (hasDerivWithinAt_filledZeroCandidate hd hc hδ hA htt hq hdecay)).congr_deriv
  unfold filledZeroWeightedPotentialDerivative
  simp only [Pi.mul_apply,Function.comp_def]
  ring

theorem filledZeroWeightedPotential_derivative_bound {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (htt : a≤t)
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroWeightedPotentialDerivative c d δ a q t|≤
      (1+26*filledZeroSizeConstant δ d)*A := by
  have hu := filledZeroCandidate_abs_le hd hc ha htt hδ hδ2 hA hq hdecay
  have hv := filledZeroCandidate_first_weighted_bound hd hc ha htt hδ hδ2 hA hq hdecay
  have hp := neckPotential_weighted_bound hδ2 (ha.trans htt)
  have hz : |zeroField t|≤1 := (Real.abs_tanh_lt_one t).le
  have hV : |neckPotential t|≤1 := by
    unfold neckPotential zeroField
    rw [abs_of_nonneg (by linarith [Real.tanh_sq_lt_one t])]
    nlinarith only [sq_nonneg (Real.tanh t)]
  have hδabs : |δ|≤2 := by rw [abs_of_pos hδ]; exact hδ2
  have hcoef : |δ-2*zeroField t|≤4 := by
    have h := abs_sub δ (2*zeroField t)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h,hδabs,hz]
  have hfirst := mul_le_mul_of_nonneg_right
    (mul_le_mul hcoef hp (by positivity) (by norm_num : (0:ℝ)≤4))
    (abs_nonneg (filledZeroCandidate c d a q t))
  have hsecond := mul_le_mul_of_nonneg_right hV
    (show 0≤Real.exp (δ*t)*|filledZeroCandidateDerivative c d a q t| by positivity)
  have h := abs_add_le
    ((δ-2*zeroField t)*(Real.exp (δ*t)*neckPotential t)*filledZeroCandidate c d a q t)
    (neckPotential t*(Real.exp (δ*t)*filledZeroCandidateDerivative c d a q t))
  simp only [abs_mul,abs_of_pos (Real.exp_pos (δ*t))] at h
  unfold filledZeroWeightedPotentialDerivative
  nlinarith only [h,hfirst,hsecond,hu,hv]

theorem filledZeroWeightedPotential_lipschitzOn {c d δ A a : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    LipschitzOnWith ⟨(1+26*filledZeroSizeConstant δ d)*A,by
      unfold filledZeroSizeConstant; positivity⟩ (filledZeroWeightedPotential c d δ a q) (Ici a) := by
  apply (convex_Ici a).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun t ht => (hasDerivWithinAt_filledZeroWeightedPotential hd hc hδ hA ht hq hdecay).hasFDerivWithinAt)
  intro t ht
  change ‖ContinuousLinearMap.toSpanSingleton ℝ (filledZeroWeightedPotentialDerivative c d δ a q t)‖ ≤ _
  simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using
    filledZeroWeightedPotential_derivative_bound hd hc ha ht hδ hδ2 hA hq hdecay


theorem filledZeroWeightedPotential_abs_bound {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (htt : a≤t)
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroWeightedPotential c d δ a q t|≤4*filledZeroSizeConstant δ d*A := by
  have hu := filledZeroCandidate_abs_le hd hc ha htt hδ hδ2 hA hq hdecay
  have hp := neckPotential_weighted_bound hδ2 (ha.trans htt)
  have hm := mul_le_mul_of_nonneg_right hp (abs_nonneg (filledZeroCandidate c d a q t))
  unfold filledZeroWeightedPotential
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos (δ*t))]
  nlinarith only [hm,hu]

end Steklov.Realization.Analytic
