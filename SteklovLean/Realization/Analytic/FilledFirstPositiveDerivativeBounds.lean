module

public import SteklovLean.Realization.Analytic.FilledFirstBoundaryRegularity
public import SteklovLean.Realization.Analytic.FilledFirstPositiveConvolution
public import SteklovLean.Realization.Analytic.NeckZeroBounds
public import SteklovLean.Realization.Analytic.UnitIntervalDerivativeBound

@[expose] public section

/-! Weighted actual first/second bounds for every c>0, retaining the
1/c loss and the indicial gap explicitly. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

def filledFirstPositiveSizeConstant (c δ : ℝ) : ℝ := 2*(2/c+3)/(1-δ)

theorem filledFirstPositiveSizeConstant_nonneg {c δ : ℝ} (hc : 0<c) (hδ1 : δ<1) : 0≤filledFirstPositiveSizeConstant c δ := by
  unfold filledFirstPositiveSizeConstant
  positivity

theorem filledFirstPotential_positive_second_weighted_bound {c δ A a t : ℝ}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|q t+(1-2*neckPotential t)*filledFirstPotential c a q t|≤
      (1+filledFirstPositiveSizeConstant c δ)*A := by
  have hu := filledFirstPotential_positive_weighted_bound hc ha hw hδ hδ1 hA ht hq hdecay
  have hcoef : |1-2*neckPotential t|≤1 := by
    have hp := neckPotential_nonneg t
    have hp1 := abs_neckPotential_le t
    have hp2 := le_abs_self (neckPotential t)
    rw [abs_le]
    constructor <;> linarith
  have hq' := mul_le_mul_of_nonneg_left (hdecay t ht) (Real.exp_pos (δ*t)).le
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  have hqs : Real.exp (δ*t)*|q t|≤A := by
    calc
      _ ≤ Real.exp (δ*t)*(A*Real.exp (-δ*t)) := hq'
      _ = (Real.exp (δ*t)*Real.exp (-δ*t))*A := by ring
      _ = _ := by rw [he,one_mul]
  have hm := mul_le_mul_of_nonneg_right hcoef
    (show 0≤Real.exp (δ*t)*|filledFirstPotential c a q t| by positivity)
  have htri := mul_le_mul_of_nonneg_left
    (abs_add_le (q t) ((1-2*neckPotential t)*filledFirstPotential c a q t)) (Real.exp_pos (δ*t)).le
  rw [abs_mul] at htri
  unfold filledFirstPositiveSizeConstant
  simp only [div_eq_mul_inv] at hu ⊢
  nlinarith only [hu,hqs,hm,htri]

theorem filledFirstPotential_positive_first_weighted_bound {c δ A a t : ℝ}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|filledFirstPotentialDerivative c a q t|≤
      (1+3*filledFirstPositiveSizeConstant c δ)*A := by
  have hK := filledFirstPositiveSizeConstant_nonneg hc hδ1
  have hn := (filledFirstDenominator_pos (by linarith : 0<c) hw).ne'
  let J := ∫ s : ℝ in Ioi a, firstField s*q s
  let f := filledFirstPrimitiveSolution c a J q
  let g := filledFirstPrimitiveDerivative c a J q
  have heq (x : ℝ) (hx : a≤x) : filledFirstPotential c a q x=f x :=
    filledFirstPotential_eq_primitive_of_decay hδ hA hx hq hdecay
  have hv (x : ℝ) (hx : t≤x) : |f x|≤(filledFirstPositiveSizeConstant c δ*A)*Real.exp (-δ*t) := by
    have h := filledFirstPotential_positive_weighted_bound hc ha hw hδ hδ1 hA (ht.trans hx) hq hdecay
    rw [heq x (ht.trans hx)] at h
    exact abs_le_exp_of_weighted_bound hδ (by positivity) hx (by simpa only [filledFirstPositiveSizeConstant,div_mul_eq_mul_div] using h)
  have hs (x : ℝ) (hx : x∈Icc t (t+1)) :
      |q x+(1-2*neckPotential x)*f x|≤((1+filledFirstPositiveSizeConstant c δ)*A)*Real.exp (-δ*t) := by
    have h := filledFirstPotential_positive_second_weighted_bound hc ha hw hδ hδ1 hA (ht.trans hx.1) hq hdecay
    rw [heq x (ht.trans hx.1)] at h
    exact abs_le_exp_of_weighted_bound hδ (by positivity) hx.1 h
  have h := unitInterval_first_derivative_bound (C := 0)
    (E := (filledFirstPositiveSizeConstant c δ*A)*Real.exp (-δ*t))
    (M := ((1+filledFirstPositiveSizeConstant c δ)*A)*Real.exp (-δ*t)) (by positivity)
    (fun x _ => hasDerivAt_filledFirstPrimitiveSolution c a J hq x)
    (fun x _ => hasDerivAt_filledFirstPrimitiveDerivative hn J hq x)
    (by simpa only [sub_zero] using hv t le_rfl)
    (by simpa only [sub_zero] using hv (t+1) (by linarith)) hs
  have hg : |filledFirstPotentialDerivative c a q t|≤
      ((1+3*filledFirstPositiveSizeConstant c δ)*A)*Real.exp (-δ*t) := by
    change |g t|≤_
    nlinarith only [h]
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  calc
    _ ≤ Real.exp (δ*t)*(((1+3*filledFirstPositiveSizeConstant c δ)*A)*Real.exp (-δ*t)) :=
      mul_le_mul_of_nonneg_left hg (Real.exp_pos (δ*t)).le
    _ = (Real.exp (δ*t)*Real.exp (-δ*t))*((1+3*filledFirstPositiveSizeConstant c δ)*A) := by ring
    _ = _ := by rw [he,one_mul]

theorem filledFirstPotential_positive_C2_weighted_bound {c δ A a t : ℝ}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*(|filledFirstPotential c a q t|+
      |derivWithin (filledFirstPotential c a q) (Ici a) t|+
      |derivWithin (filledFirstPotentialDerivative c a q) (Ici a) t|)≤
        (2+5*filledFirstPositiveSizeConstant c δ)*A := by
  have hn := (filledFirstDenominator_pos (by linarith : 0<c) hw).ne'
  rw [(hasDerivWithinAt_filledFirstPotential hδ hA ht hq hdecay).derivWithin (uniqueDiffOn_Ici a t ht),
    (hasDerivWithinAt_filledFirstPotentialDerivative hn hδ hA ht hq hdecay).derivWithin (uniqueDiffOn_Ici a t ht)]
  have h0 := filledFirstPotential_positive_weighted_bound hc ha hw hδ hδ1 hA ht hq hdecay
  have h1 := filledFirstPotential_positive_first_weighted_bound hc ha hw hδ hδ1 hA ht hq hdecay
  have h2 := filledFirstPotential_positive_second_weighted_bound hc ha hw hδ hδ1 hA ht hq hdecay
  unfold filledFirstPositiveSizeConstant at *
  simp only [div_eq_mul_inv] at h0 h1 h2 ⊢
  nlinarith only [h0,h1,h2]

end Steklov.Realization.Analytic
