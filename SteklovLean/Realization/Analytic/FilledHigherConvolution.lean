module

public import SteklovLean.Realization.Analytic.FilledHigherGreenCoefficient
public import SteklovLean.Realization.Analytic.RealLaplaceKernel

@[expose] public section

/-! Actual higher-mode Green/source integrability and a uniform exponentially
weighted value bound. This is not the differentiated inverse theorem. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory

theorem integral_laplaceKernel_halfLine_le {β : ℝ} (hβ : 0<β) (a t : ℝ) :
    (∫ s : ℝ in Ioi a, Real.exp (-β*|t-s|))≤2/β := by
  have hi := integrable_laplaceKernel hβ t
  have h := intervalIntegral.integral_Iic_add_Ioi (b := a) hi.integrableOn hi.integrableOn
  have hn : 0≤∫ s : ℝ in Iic a, Real.exp (-β*|t-s|) :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  rw [integral_laplaceKernel hβ t] at h
  linarith only [h,hn]

theorem weighted_exponential_kernel_bound {δ k t s : ℝ} (hδ : 0≤δ) :
    Real.exp (-k*|t-s|)*Real.exp (-δ*s) ≤
      Real.exp (-δ*t)*Real.exp (-(k-δ)*|t-s|) := by
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (le_abs_self (t-s)) hδ
  nlinarith only [h]

theorem filledHigherGreen_source_majorant {k c d δ A a t s : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hA : 0≤A)
    (ht : a≤t) (hs : a≤s) {q : ℝ → ℝ}
    (hq : |q s|≤A*Real.exp (-δ*s)) :
    |filledHigherGreen k c d a t s*q s|≤
      ((4*A/k)*Real.exp (-δ*t))*Real.exp (-(k-δ)*|t-s|) := by
  have hk0 : 0<k := by linarith
  have hr : |t-s|≤t+s-2*a := by rw [abs_le]; constructor <;> linarith
  have he : Real.exp (-k*(t+s-2*a))≤Real.exp (-k*|t-s|) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr hk0.le]
  have hG := abs_filledHigherGreen_bound hk hc hd a t s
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

def filledHigherPotential (k c d a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi a, filledHigherGreen k c d a t s*q s

theorem filledHigherPotential_weighted_bound {k c d δ A a t : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδk : δ<k) (hA : 0≤A)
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
    exact filledHigherGreen_source_majorant hk hc hd hδ hA ht hs.le (hdecay s hs.le)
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
