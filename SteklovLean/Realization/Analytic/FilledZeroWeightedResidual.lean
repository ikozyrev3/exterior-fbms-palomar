module

public import SteklovLean.Realization.Analytic.FilledZeroFirstBound

@[expose] public section

/-! Genuine derivatives of the weighted remainder exp(delta*t)*(u-C).
The weight is differentiated explicitly, as required by the article norm. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

def filledZeroWeightedResidual (c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*(filledZeroCandidate c d a q t-filledZeroEndConstant c d a q)

def filledZeroWeightedFirst (c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (δ*t)*filledZeroCandidateDerivative c d a q t

def filledZeroWeightedResidualFirst (c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  δ*filledZeroWeightedResidual c d δ a q t+filledZeroWeightedFirst c d δ a q t

def filledZeroWeightedResidualSecond (c d δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  δ^2*filledZeroWeightedResidual c d δ a q t+2*δ*filledZeroWeightedFirst c d δ a q t+
    Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t)

theorem hasDerivWithinAt_filledZeroWeightedResidual {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledZeroWeightedResidual c d δ a q)
      (filledZeroWeightedResidualFirst c d δ a q t) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  apply (he.mul ((hasDerivWithinAt_filledZeroCandidate hd hc hδ hA htt hq hdecay).sub_const
    (filledZeroEndConstant c d a q))).congr_deriv
  unfold filledZeroWeightedResidualFirst filledZeroWeightedResidual filledZeroWeightedFirst
  simp only [Function.comp_def]
  ring

theorem hasDerivWithinAt_filledZeroWeightedFirst {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledZeroWeightedFirst c d δ a q)
      (δ*filledZeroWeightedFirst c d δ a q t+
        Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t)) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  apply (he.mul (hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA htt hq hdecay)).congr_deriv
  unfold filledZeroWeightedFirst
  simp only [Function.comp_def]
  ring

theorem hasDerivWithinAt_filledZeroWeightedResidualFirst {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledZeroWeightedResidualFirst c d δ a q)
      (filledZeroWeightedResidualSecond c d δ a q t) (Ici a) t := by
  apply (((hasDerivWithinAt_filledZeroWeightedResidual hd hc hδ hA htt hq hdecay).const_mul δ).add
    (hasDerivWithinAt_filledZeroWeightedFirst hd hc hδ hA htt hq hdecay)).congr_deriv
  unfold filledZeroWeightedResidualSecond filledZeroWeightedResidualFirst
  ring

theorem filledZeroWeightedResidual_C2_size_bound {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (htt : a≤t)
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroEndConstant c d a q|+|filledZeroWeightedResidual c d δ a q t|+
      |filledZeroWeightedResidualFirst c d δ a q t|+
      |filledZeroWeightedResidualSecond c d δ a q t| ≤
        (6+65*filledZeroSizeConstant δ d)*A := by
  have h0 : |filledZeroEndConstant c d a q|+|filledZeroWeightedResidual c d δ a q t|≤
      filledZeroSizeConstant δ d*A := by
    simpa only [filledZeroWeightedResidual,abs_mul,abs_of_pos (Real.exp_pos (δ*t)),filledZeroSizeConstant]
      using filledZeroCandidate_uniform_size hd hc ha htt hδ hδ2 hA q hq hdecay
  have hv : |filledZeroWeightedFirst c d δ a q t|≤(1+10*filledZeroSizeConstant δ d)*A := by
    simpa only [filledZeroWeightedFirst,abs_mul,abs_of_pos (Real.exp_pos (δ*t))]
      using filledZeroCandidate_first_weighted_bound hd hc ha htt hδ hδ2 hA hq hdecay
  have h2 : |Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t)|≤
      (1+8*filledZeroSizeConstant δ d)*A := by
    have h := filledZeroCandidate_second_weighted_bound hd hc ha htt hδ hδ2 hA hq hdecay
    rw [(hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA htt hq hdecay).derivWithin
      (uniqueDiffOn_Ici a t htt)] at h
    simpa only [abs_mul,abs_of_pos (Real.exp_pos (δ*t))] using h
  have hp : |filledZeroWeightedResidualFirst c d δ a q t|≤
      2*|filledZeroWeightedResidual c d δ a q t|+|filledZeroWeightedFirst c d δ a q t| := by
    unfold filledZeroWeightedResidualFirst
    have h := abs_add_le (δ*filledZeroWeightedResidual c d δ a q t) (filledZeroWeightedFirst c d δ a q t)
    rw [abs_mul,abs_of_pos hδ] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right hδ2 (abs_nonneg (filledZeroWeightedResidual c d δ a q t))]
  have hs : |filledZeroWeightedResidualSecond c d δ a q t|≤
      4*|filledZeroWeightedResidual c d δ a q t|+4*|filledZeroWeightedFirst c d δ a q t|+
        |Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t)| := by
    unfold filledZeroWeightedResidualSecond
    have h0 := abs_add_le (δ^2*filledZeroWeightedResidual c d δ a q t)
      (2*δ*filledZeroWeightedFirst c d δ a q t)
    have h1 := abs_add_le
      (δ^2*filledZeroWeightedResidual c d δ a q t+2*δ*filledZeroWeightedFirst c d δ a q t)
      (Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t))
    have h : |δ^2*filledZeroWeightedResidual c d δ a q t+2*δ*filledZeroWeightedFirst c d δ a q t+
        Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t)| ≤
        |δ^2*filledZeroWeightedResidual c d δ a q t|+|2*δ*filledZeroWeightedFirst c d δ a q t|+
          |Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t)| := by
      linarith only [h0,h1]
    simp only [abs_mul,abs_pow,abs_of_pos hδ,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    rw [← abs_mul (Real.exp (δ*t)) (q t-2*neckPotential t*filledZeroCandidate c d a q t)] at h
    have hd2 : δ^2≤4 := by nlinarith only [hδ,hδ2]
    nlinarith only [h,mul_le_mul_of_nonneg_right hd2 (abs_nonneg (filledZeroWeightedResidual c d δ a q t)),
      mul_le_mul_of_nonneg_right hδ2 (abs_nonneg (filledZeroWeightedFirst c d δ a q t))]
  nlinarith only [h0,hv,h2,hp,hs,abs_nonneg (filledZeroEndConstant c d a q)]

end Steklov.Realization.Analytic
