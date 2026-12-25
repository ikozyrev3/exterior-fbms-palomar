module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonKernel

@[expose] public section

/-! # A radius-uniform integrable majorant for centered conjugate integrals -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_e0bddb2c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem unit_fourier_exp (x : ℝ) :
    (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [unit_fourier_eq_circleMap]
  simp only [circleMap, Complex.ofReal_one, zero_add, one_mul]
  congr 1
  ring

theorem unitCircle_chord_lower_bound {x : ℝ} (hx : |x| ≤ Real.pi) :
    (2 / Real.pi) * |x| ≤ ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) - 1‖ := by
  rw [unit_fourier_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hs := Real.mul_abs_le_abs_sin (x := x/2) (by rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]; linarith)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hs
  calc
    _ = 2 * ((2 / Real.pi) * (|x| / 2)) := by ring
    _ ≤ 2 * |Real.sin (x/2)| := mul_le_mul_of_nonneg_left hs (by norm_num)

theorem abs_circleConjugatePoissonKernel_coe_le_of_pos {r x : ℝ}
    (hr0 : 0 < r) (hx : |x| ≤ Real.pi) (hx0 : x ≠ 0) :
    |circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))| ≤ Real.pi / |x| := by
  have hs := unitCircle_chord_lower_bound hx
  have hxpos := abs_pos.mpr hx0
  have hd : 0 < ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) - 1‖ :=
    lt_of_lt_of_le (mul_pos (by positivity) hxpos) hs
  have hθ : (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) ≠ 1 :=
    sub_ne_zero.mp (norm_pos_iff.mp hd)
  apply (abs_circleConjugatePoissonKernel_le_chord_of_pos hr0 _ hθ).trans
  apply (div_le_div_iff₀ hd hxpos).mpr
  have he : (2 * |x|) / Real.pi ≤ ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) - 1‖ := by
    simpa only [div_mul_eq_mul_div] using hs
  simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp he


theorem centered_conjugate_source_bound_of_pos {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r x : ℝ}
    (hr0 : 0 < r) (hx : |x| ≤ Real.pi) (hx0 : x ≠ 0)
    (θ : AddCircle (2 * Real.pi)) :
    |circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi)) *
      (values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ)| ≤
      Real.pi * ‖q‖ * |x| ^ ((α : ℝ)-1) := by
  have hn : ‖(x : AddCircle (2 * Real.pi))‖ = |x| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (show 2 * Real.pi ≠ 0 by positivity)).mpr
    simpa only [abs_of_pos (show 0 < 2 * Real.pi by positivity), mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hx
  have hd : dist (θ-(x : AddCircle (2 * Real.pi))) θ = |x| := by
    rw [dist_eq_norm]
    have he : (θ-(x : AddCircle (2 * Real.pi)))-θ = -(x : AddCircle (2 * Real.pi)) := by abel
    rw [he, norm_neg, hn]
  have hq := values_holder_bound q (θ-(x : AddCircle (2 * Real.pi))) θ
  rw [hd] at hq
  calc
    _ = |circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))| *
        |values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ| := abs_mul _ _
    _ ≤ (Real.pi / |x|) * (‖q‖ * |x| ^ (α : ℝ)) :=
      mul_le_mul (abs_circleConjugatePoissonKernel_coe_le_of_pos hr0 hx hx0) hq
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub (abs_pos.mpr hx0), Real.rpow_one]
      ring


theorem intervalIntegrable_conjugate_majorant {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume (-Real.pi) Real.pi := by
  have hp : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume 0 Real.pi := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi) (by linarith : -1 < (α : ℝ)-1)).congr_uIoo
    intro x hx
    rw [uIoo_of_lt Real.pi_pos] at hx
    change x ^ ((α : ℝ)-1) = |x| ^ ((α : ℝ)-1)
    rw [abs_of_pos hx.1]
  have hn : IntervalIntegrable (fun x : ℝ => |x| ^ ((α : ℝ)-1)) volume (-Real.pi) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [abs_neg, neg_neg, neg_zero] using hp.symm
  exact hn.trans hp

end Steklov.Realization.Analytic.Holder
