module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The actual two-sided real exponential kernel and its L1 mass. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory

theorem laplaceKernel_left {β t s : ℝ} (hs : s≤t) :
    Real.exp (-β*|t-s|)=Real.exp (-β*t)*Real.exp (β*s) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hs),← Real.exp_add]
  congr 1
  ring

theorem laplaceKernel_right {β t s : ℝ} (hs : t≤s) :
    Real.exp (-β*|t-s|)=Real.exp (β*t)*Real.exp (-β*s) := by
  rw [abs_of_nonpos (sub_nonpos.mpr hs),← Real.exp_add]
  congr 1
  ring

theorem integrable_laplaceKernel {β : ℝ} (hβ : 0<β) (t : ℝ) :
    Integrable (fun s : ℝ => Real.exp (-β*|t-s|)) := by
  have hl : IntegrableOn (fun s : ℝ => Real.exp (-β*|t-s|)) (Iic t) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hβ t).const_mul (Real.exp (-β*t)))
      (fun s hs => (laplaceKernel_left hs).symm) measurableSet_Iic
  have hr : IntegrableOn (fun s : ℝ => Real.exp (-β*|t-s|)) (Ioi t) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) t).const_mul (Real.exp (β*t)))
      (fun s hs => (laplaceKernel_right hs.le).symm) measurableSet_Ioi
  have h := hl.union hr
  rwa [Iic_union_Ioi,integrableOn_univ] at h

theorem integral_laplaceKernel {β : ℝ} (hβ : 0<β) (t : ℝ) :
    (∫ s : ℝ, Real.exp (-β*|t-s|))=2/β := by
  have hi := integrable_laplaceKernel hβ t
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  rw [setIntegral_congr_fun measurableSet_Iic (fun s hs => laplaceKernel_left hs),
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => laplaceKernel_right hs.le),
    integral_const_mul,integral_const_mul,integral_exp_mul_Iic hβ t,
    integral_exp_mul_Ioi (neg_neg_of_pos hβ) t]
  have he : Real.exp (-β*t)*Real.exp (β*t)=1 := by
    rw [← Real.exp_add,show -β*t+β*t=0 by ring,Real.exp_zero]
  field_simp
  simp only [neg_mul] at he
  nlinarith only [he]

end Steklov.Realization.Analytic
