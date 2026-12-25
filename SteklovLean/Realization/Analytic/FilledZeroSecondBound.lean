module

public import SteklovLean.Realization.Analytic.FilledZeroBoundaryRegularity

@[expose] public section

/-! Quantitative weighted second-derivative control for the actual zero-mode
candidate, including the one-sided derivative at the closed lower boundary. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

def filledZeroSizeConstant (δ d : ℝ) : ℝ :=
  (11*(2/δ+1/δ^2))*(1+|d|⁻¹)

theorem filledZeroCandidate_abs_le {c d δ A t₀ t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ht₀ : 0≤t₀) (htt : t₀≤t)
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroCandidate c d t₀ q t| ≤ filledZeroSizeConstant δ d*A := by
  have h := filledZeroCandidate_uniform_size hd hc ht₀ htt hδ hδ2 hA q hq hdecay
  have he : 1≤Real.exp (δ*t) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hδ.le (ht₀.trans htt))
  have hm := mul_le_mul_of_nonneg_right he
    (abs_nonneg (filledZeroCandidate c d t₀ q t-filledZeroEndConstant c d t₀ q))
  have ha := abs_add_le (filledZeroCandidate c d t₀ q t-filledZeroEndConstant c d t₀ q)
    (filledZeroEndConstant c d t₀ q)
  rw [sub_add_cancel] at ha
  simp only [one_mul] at hm
  exact ha.trans (by simpa only [filledZeroSizeConstant] using (by linarith only [h,hm]))

theorem neckPotential_weighted_bound {δ t : ℝ} (hδ : δ≤2) (ht : 0≤t) :
    Real.exp (δ*t)*|neckPotential t|≤4 := by
  have hp : 0≤neckPotential t := by
    unfold neckPotential zeroField
    linarith [Real.tanh_sq_lt_one t]
  rw [abs_of_nonneg hp]
  have hm := mul_le_mul_of_nonneg_left (neckPotential_le_four_exp t) (Real.exp_pos (δ*t)).le
  have he : Real.exp (δ*t+(-2*t))≤1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hδ) ht]
  rw [Real.exp_add] at he
  nlinarith only [hm,he]

theorem filledZeroCandidate_second_weighted_bound {c d δ A t₀ t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ht₀ : 0≤t₀) (htt : t₀≤t)
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|derivWithin (filledZeroCandidateDerivative c d t₀ q) (Ici t₀) t| ≤
      (1+8*filledZeroSizeConstant δ d)*A := by
  rw [(hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA htt hq hdecay).derivWithin
    (uniqueDiffOn_Ici t₀ t htt)]
  have hu := filledZeroCandidate_abs_le hd hc ht₀ htt hδ hδ2 hA hq hdecay
  have hp := neckPotential_weighted_bound hδ2 (ht₀.trans htt)
  have hq' := mul_le_mul_of_nonneg_left (hdecay t htt) (Real.exp_pos (δ*t)).le
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  have hq'' : Real.exp (δ*t)*|q t|≤A := by
    calc
      _ ≤ Real.exp (δ*t)*(A*Real.exp (-δ*t)) := hq'
      _ = A := by calc
        _ = (Real.exp (δ*t)*Real.exp (-δ*t))*A := by ring
        _ = A := by rw [he,one_mul]
  have hm := mul_le_mul_of_nonneg_right hp (abs_nonneg (filledZeroCandidate c d t₀ q t))
  have ha := mul_le_mul_of_nonneg_left
    (abs_sub (q t) (2*neckPotential t*filledZeroCandidate c d t₀ q t)) (Real.exp_pos (δ*t)).le
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
  nlinarith only [hu,hm,ha,hq'']

end Steklov.Realization.Analytic
