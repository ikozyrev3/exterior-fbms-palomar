module

public import SteklovLean.Realization.Analytic.FilledZeroEndConstant
public import SteklovLean.Realization.Analytic.NeckRadialCoefficientLimits

@[expose] public section

/-! Actual exponential asymptotics of the renormalized zero-mode formula.
The function is defined by a constant and the literal convergent tail integral.
Its differential equation and Robin boundary condition are not asserted here. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Filter

def filledZeroCandidate (c d t₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.tanh t*filledZeroEndConstant c d t₀ q+
    ∫ x : ℝ in Ioi 0, filledZeroTailKernel t x*q (t+x)

theorem filledZeroCandidate_remainder_bound {c d t₀ δ A t : ℝ}
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A) (ht : 0≤t) (ht₀ : t₀≤t)
    (q : ℝ → ℝ) (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroCandidate c d t₀ q t-filledZeroEndConstant c d t₀ q| ≤
      (4*|filledZeroEndConstant c d t₀ q|+A*(2/δ+1/δ^2))*Real.exp (-δ*t) := by
  have htail := (filledZeroTail_weighted_bound hδ hA q hq
    (fun x hx => hdecay (t+x) (by linarith))).2
  have hw : |Real.tanh t-1| ≤ 4*Real.exp (-2*t) := by
    have h := (Neck.zeroField_error_le_potential ht).2.trans (Neck.neckPotential_le_four_exp t)
    rw [abs_of_nonpos (by linarith [Real.tanh_lt_one t] : Real.tanh t-1≤0)]
    change -(Real.tanh t-1)≤_
    change 1-Real.tanh t≤4*Real.exp (-2*t) at h
    linarith only [h]
  have he : Real.exp (-2*t)≤Real.exp (-δ*t) := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hδ2) ht])
  have hw' := hw.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤4))
  have hmul := mul_le_mul_of_nonneg_right hw' (abs_nonneg (filledZeroEndConstant c d t₀ q))
  have hrepr : filledZeroCandidate c d t₀ q t-filledZeroEndConstant c d t₀ q =
      (Real.tanh t-1)*filledZeroEndConstant c d t₀ q+
        ∫ x : ℝ in Ioi 0, filledZeroTailKernel t x*q (t+x) := by
    unfold filledZeroCandidate
    ring
  rw [hrepr]
  have hab := abs_add_le ((Real.tanh t-1)*filledZeroEndConstant c d t₀ q)
    (∫ x : ℝ in Ioi 0, filledZeroTailKernel t x*q (t+x))
  rw [abs_mul] at hab
  nlinarith only [hab,hmul,htail]

theorem filledZeroCandidate_weighted_remainder {c d t₀ δ A t : ℝ}
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A) (ht : 0≤t) (ht₀ : t₀≤t)
    (q : ℝ → ℝ) (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|filledZeroCandidate c d t₀ q t-filledZeroEndConstant c d t₀ q| ≤
      4*|filledZeroEndConstant c d t₀ q|+A*(2/δ+1/δ^2) := by
  have h := mul_le_mul_of_nonneg_left
    (filledZeroCandidate_remainder_bound (c := c) (d := d) hδ hδ2 hA ht ht₀ q hq hdecay)
    (Real.exp_pos (δ*t)).le
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  calc
    _ ≤ Real.exp (δ*t)*((4*|filledZeroEndConstant c d t₀ q|+A*(2/δ+1/δ^2))*Real.exp (-δ*t)) := h
    _ = (Real.exp (δ*t)*Real.exp (-δ*t))*(4*|filledZeroEndConstant c d t₀ q|+A*(2/δ+1/δ^2)) := by ring
    _ = _ := by rw [he,one_mul]


theorem filledZeroCandidate_uniform_size {c d t₀ δ A t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ht₀ : 0≤t₀) (htt : t₀≤t)
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (q : ℝ → ℝ) (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroEndConstant c d t₀ q|+
      Real.exp (δ*t)*|filledZeroCandidate c d t₀ q t-filledZeroEndConstant c d t₀ q| ≤
        (11*(2/δ+1/δ^2))*(1+|d|⁻¹)*A := by
  have he := filledZeroEndConstant_uniform_d_bound hd hc hδ hA ht₀ q hq
    (fun x hx => hdecay (t₀+x) (by linarith))
  have hr := filledZeroCandidate_weighted_remainder (c := c) (d := d)
    hδ hδ2 hA (ht₀.trans htt) htt q hq hdecay
  have hp : 0≤|d|⁻¹*A*(2/δ+1/δ^2) := by positivity
  nlinarith only [he,hr,hp]

end Steklov.Realization.Analytic
