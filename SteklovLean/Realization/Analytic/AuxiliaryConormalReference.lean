module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import SteklovLean.Realization.Analytic.AuxiliaryConormalTraces
public import SteklovLean.Realization.Analytic.StripTraces

@[expose] public section

/-! **lem:conormal: the trace spaces are the reference trace spaces.** `InT1 α B` and `InT2 α B` describe exactly the elements of the carriers
`halfNeumannC1Submodule α`, `halfNeumannC2Submodule α` used at the half cuts of the reference operator, with comparable norms. The Euclidean conormal
does not have this property. -/
noncomputable section
open scoped NNReal
open Set
namespace Steklov.Realization.Analytic
open Holder Neck Jets
variable {α : ℝ≥0} {B : ℝ} {f : ℝ → ℝ}

theorem lt_halfAngle : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]

theorem Jets.HB.nonneg_half (hf : HB HalfAngle (hd α) B f) : 0 ≤ B :=
  (abs_nonneg _).trans (hf.bound _ (edge_mem (.inl rfl)))

/-- A function in `T^{1,α}_H` is an element of the reference space, with norm at most `B`. -/
theorem Jets.InT1.exists_jet (hα : 0 < (α : ℝ)) (h : InT1 α B f) :
    ∃ F ∈ halfNeumannC1Submodule α, (∀ t : NeckHalfAngle, F.val.1 t = f t.val) ∧ ‖F‖ ≤ B := by
  obtain ⟨f', hd', h0, h1, e1, e2⟩ := h
  obtain ⟨F, hF, hQ, hn⟩ := exists_intervalC1Jet_of_bounds lt_halfAngle (α := α) h0.nonneg_half hd' (continuousOn_of_holder hα h1.incr) h0.bound h1.bound h1.incr
  refine ⟨F, (mem_halfNeumannC1Submodule_iff α F).mpr fun right => ?_, hF, hn⟩
  cases right
  · exact (hQ _).trans e2
  · exact (hQ _).trans e1


/-- A function with a derivative bounded by `B` has Hölder constant `4B` on the interval, for `0 < α ≤ 1`. -/
theorem HB_of_deriv (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {g : ℝ → ℝ} (hB : 0 ≤ B) (h : ∀ t ∈ HalfAngle, HasDerivWithinAt f (g t) HalfAngle t)
    (h0 : ∀ t ∈ HalfAngle, |f t| ≤ B) (h1 : ∀ t ∈ HalfAngle, |g t| ≤ B) : HB HalfAngle (hd α) (4 * B) f := by
  refine ⟨fun t ht => (h0 t ht).trans (by linarith), fun x hx y hy => ?_⟩
  have h2 : |f x - f y| ≤ B * |x - y| := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le h h1 hy hx
  refine h2.trans ?_
  rw [mul_comm 4 B, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h3 : |x - y| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1, hy.2, Real.pi_lt_d2], by linarith [hx.2, hy.1, Real.pi_lt_d2]⟩
  unfold hd
  rw [Real.dist_eq]
  rcases le_total |x - y| 1 with h4 | h4
  · have := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) h4 hα.le hα1
    rw [Real.rpow_one] at this
    linarith [Real.rpow_nonneg (abs_nonneg (x - y)) (α : ℝ)]
  · have := Real.one_le_rpow h4 hα.le
    linarith


end Steklov.Realization.Analytic
