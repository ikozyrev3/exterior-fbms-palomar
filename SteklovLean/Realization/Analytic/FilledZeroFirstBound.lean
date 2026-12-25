module

public import SteklovLean.Realization.Analytic.FilledZeroSecondBound
public import SteklovLean.Realization.Analytic.UnitIntervalDerivativeBound

@[expose] public section

/-! Uniform exponential first-derivative bound for the actual zero-mode
solution, proved by a unit-interval finite difference and the second bound. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

theorem filledZeroCandidate_first_weighted_bound {c d δ A t₀ t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ht₀ : 0≤t₀) (htt : t₀≤t)
    (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|filledZeroCandidateDerivative c d t₀ q t| ≤
      (1+10*filledZeroSizeConstant δ d)*A := by
  let J := ∫ s : ℝ in Ioi t₀, zeroField s*q s
  let f := filledZeroPrimitiveSolution c d t₀ J q
  let g := filledZeroPrimitiveDerivative c d t₀ J q
  let C := filledZeroEndConstant c d t₀ q
  let K := filledZeroSizeConstant δ d
  have hK : 0≤K := by dsimp [K,filledZeroSizeConstant]; positivity
  have heq (x : ℝ) (hx : t₀≤x) : filledZeroCandidate c d t₀ q x=f x :=
    filledZeroCandidate_eq_primitive_of_decay hd hc hδ hA hx hq hdecay
  have hv (x : ℝ) (hx : t≤x) : |f x-C|≤K*A*Real.exp (-δ*t) := by
    have hs := filledZeroCandidate_uniform_size hd hc ht₀ (htt.trans hx) hδ hδ2 hA q hq hdecay
    have hw : Real.exp (δ*x)*|f x-C|≤K*A := by
      rw [heq x (htt.trans hx)] at hs
      change |C|+Real.exp (δ*x)*|f x-C|≤K*A at hs
      linarith only [hs,abs_nonneg C]
    exact abs_le_exp_of_weighted_bound hδ.le (mul_nonneg hK hA) hx hw
  have hh (x : ℝ) (hx : x∈Icc t (t+1)) :
      |q x-2*neckPotential x*f x|≤((1+8*K)*A)*Real.exp (-δ*t) := by
    have hs := filledZeroCandidate_second_weighted_bound hd hc ht₀ (htt.trans hx.1) hδ hδ2 hA hq hdecay
    rw [(hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA (htt.trans hx.1) hq hdecay).derivWithin
      (uniqueDiffOn_Ici t₀ x (htt.trans hx.1)),heq x (htt.trans hx.1)] at hs
    exact abs_le_exp_of_weighted_bound hδ.le (by positivity : 0≤(1+8*K)*A) hx.1 hs
  have hu := unitInterval_first_derivative_bound
    (f := f) (g := g) (h := fun x => q x-2*neckPotential x*f x)
    (t := t) (C := C) (E := K*A*Real.exp (-δ*t))
    (M := ((1+8*K)*A)*Real.exp (-δ*t)) (by positivity)
    (fun x _ => hasDerivAt_filledZeroPrimitiveSolution c d t₀ J hq x)
    (fun x _ => hasDerivAt_filledZeroPrimitiveDerivative hd c t₀ J hq x)
    (hv t le_rfl) (hv (t+1) (by linarith)) hh
  have hg : |filledZeroCandidateDerivative c d t₀ q t|≤
      ((1+10*K)*A)*Real.exp (-δ*t) := by
    change |g t|≤_
    nlinarith only [hu]
  have hm := mul_le_mul_of_nonneg_left hg (Real.exp_pos (δ*t)).le
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  calc
    _ ≤ Real.exp (δ*t)*(((1+10*K)*A)*Real.exp (-δ*t)) := hm
    _ = (Real.exp (δ*t)*Real.exp (-δ*t))*((1+10*K)*A) := by ring
    _ = _ := by rw [he,one_mul]


end Steklov.Realization.Analytic
