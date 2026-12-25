module

public import SteklovLean.Realization.Analytic.FilledHigherConvolution
public import SteklovLean.Realization.Analytic.FilledPositiveParameterBounds

@[expose] public section

/-! Actual higher Green bounds and weighted integrability for every c>0,
retaining the exact critical relation and the original uniform constants. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck
theorem abs_filledHigherGreen_positive_bound {k c d : ℝ} (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2)
    (a t s : ℝ) :
    |filledHigherGreen k c d a t s| ≤
      (2/k)*(Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a))) := by
  have hk0 : 0<k := by linarith
  have hD : 0<2*k*(k^2-1) := by
    have hs : 0<k^2-1 := by nlinarith only [hk,sq_nonneg (k-2)]
    positivity
  have hR := abs_filledModeReflection_le_one_of_critical (show 1≤k by linarith) hc hcritical
  have h1 := mul_le_mul (filledMode_abs_factors hk0.le (min t s)).1
    (filledMode_abs_factors hk0.le (max t s)).2 (abs_nonneg _) (by positivity : 0≤k+1)
  have h2 := mul_le_mul (filledMode_abs_factors hk0.le t).2
    (filledMode_abs_factors hk0.le s).2 (abs_nonneg _) (by positivity : 0≤k+1)
  have h2' := mul_le_mul hR h2 (by positivity) zero_le_one
  have hn := abs_add_le
    (Real.exp (-k*|t-s|)*(k-zeroField (min t s))*(k+zeroField (max t s)))
    (filledModeReflection k c d*Real.exp (-k*(t+s-2*a))*(k+zeroField t)*(k+zeroField s))
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)] at hn
  have hnum : |Real.exp (-k*|t-s|)*(k-zeroField (min t s))*(k+zeroField (max t s))+
      filledModeReflection k c d*Real.exp (-k*(t+s-2*a))*(k+zeroField t)*(k+zeroField s)| ≤
      (Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))*(k+1)^2 := by
    nlinarith only [hn,mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-k*|t-s|)).le,
      mul_le_mul_of_nonneg_left h2' (Real.exp_pos (-k*(t+s-2*a))).le]
  have hpoly : (k+1)^2≤4*(k^2-1) := by nlinarith only [hk,sq_nonneg (k-2)]
  have hm := mul_le_mul_of_nonneg_left hpoly
    (show 0≤Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)) by positivity)
  unfold filledHigherGreen
  rw [abs_div,abs_neg,abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  have he : (2/k)*(Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))*(2*k*(k^2-1)) =
      (Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a)))*(4*(k^2-1)) := by
    field_simp
    ring
  rw [he]
  exact hnum.trans hm

theorem filledHigherGreen_positive_source_majorant {k c d δ A a t s : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hA : 0≤A)
    (ht : a≤t) (hs : a≤s) {q : ℝ → ℝ}
    (hq : |q s|≤A*Real.exp (-δ*s)) :
    |filledHigherGreen k c d a t s*q s|≤
      ((4*A/k)*Real.exp (-δ*t))*Real.exp (-(k-δ)*|t-s|) := by
  have hk0 : 0<k := by linarith
  have hr : |t-s|≤t+s-2*a := by rw [abs_le]; constructor <;> linarith
  have he : Real.exp (-k*(t+s-2*a))≤Real.exp (-k*|t-s|) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr hk0.le]
  have hG := abs_filledHigherGreen_positive_bound hk hc hcritical a t s
  have hGb : |filledHigherGreen k c d a t s|≤(4/k)*Real.exp (-k*|t-s|) := by
    calc
      _ ≤ (2/k)*(Real.exp (-k*|t-s|)+Real.exp (-k*(t+s-2*a))) := hG
      _ ≤ (2/k)*(Real.exp (-k*|t-s|)+Real.exp (-k*|t-s|)) :=
        mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)
      _ = _ := by ring
  rw [abs_mul]
  have hp := mul_le_mul hGb hq (abs_nonneg _) (by positivity : 0≤(4/k)*Real.exp (-k*|t-s|))
  have hw := mul_le_mul_of_nonneg_left (weighted_exponential_kernel_bound (t := t) (s := s) (k := k) hδ)
    (show 0≤4*A/k by positivity)
  calc
    _ ≤ ((4/k)*Real.exp (-k*|t-s|))*(A*Real.exp (-δ*s)) := hp
    _ = (4*A/k)*(Real.exp (-k*|t-s|)*Real.exp (-δ*s)) := by ring
    _ ≤ (4*A/k)*(Real.exp (-δ*t)*Real.exp (-(k-δ)*|t-s|)) := hw
    _ = _ := by ring

theorem filledHigherPotential_positive_weighted_bound {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
    (ht : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    IntegrableOn (fun s => filledHigherGreen k c d a t s*q s) (Ioi a) ∧
      Real.exp (δ*t)*|filledHigherPotential k c d a q t|≤8*A/(k*(k-δ)) := by
  have hk0 : 0<k := by linarith
  have hb : 0<k-δ := sub_pos.mpr hδk
  let C := (4*A/k)*Real.exp (-δ*t)
  have hC : 0≤C := by dsimp [C]; positivity
  have hi : IntegrableOn (fun s : ℝ => C*Real.exp (-(k-δ)*|t-s|)) (Ioi a) :=
    (integrable_laplaceKernel hb t).integrableOn.const_mul C
  have hG : Continuous (fun s => filledHigherGreen k c d a t s) :=
    (continuous_filledHigherGreen k c d a t).congr (fun s => filledHigherGreen_symm k c d a s t)
  have hm : ∀ᵐ s ∂(volume.restrict (Ioi a)),
      ‖filledHigherGreen k c d a t s*q s‖≤C*Real.exp (-(k-δ)*|t-s|) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact filledHigherGreen_positive_source_majorant hk hc hcritical hδ hA ht hs.le (hdecay s hs.le)
  refine ⟨hi.mono' (hG.mul hq).aestronglyMeasurable hm,?_⟩
  have hn := norm_integral_le_of_norm_le hi hm
  rw [Real.norm_eq_abs,integral_const_mul] at hn
  have hp := mul_le_mul_of_nonneg_left (integral_laplaceKernel_halfLine_le hb a t) hC
  have hu : |filledHigherPotential k c d a q t|≤C*(2/(k-δ)) := hn.trans hp
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  have hw := mul_le_mul_of_nonneg_left hu (Real.exp_pos (δ*t)).le
  calc
    _ ≤ Real.exp (δ*t)*(C*(2/(k-δ))) := hw
    _ = (Real.exp (δ*t)*Real.exp (-δ*t))*(8*A/(k*(k-δ))) := by dsimp [C]; field_simp; ring
    _ = _ := by rw [he,one_mul]

end Steklov.Realization.Analytic
