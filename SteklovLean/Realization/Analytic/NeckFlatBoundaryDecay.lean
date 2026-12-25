module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryCorrection
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreenBounds

@[expose] public section

/-! Genuine exponential damping of the flat finite-neck correction in the interior. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set

theorem sinh_div_le_exp_sub {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hxL : x ≤ L) :
    |Real.sinh x/Real.sinh L| ≤ Real.exp (x-L) := by
  have hden : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  rw [abs_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr hx) hden.le),div_le_iff₀ hden]
  have h0 : Real.exp (x-L)*Real.exp L = Real.exp x := by
    rw [← Real.exp_add,sub_add_cancel]
  have h1 : Real.exp (x-L)*Real.exp (-L) = Real.exp (x-2*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (x-2*L) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.sinh_eq,Real.sinh_eq]
  nlinarith only [h0,h1,h2]

theorem abs_flatBoundaryCorrection_interior_decay {k S δ s : ℝ} (hk : 0 < k) (hS : 0 < S)
    (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) (a b : ℝ) :
    |flatBoundaryCorrection k S a b s| ≤ (|a|+|b|)*Real.exp (-k*δ) := by
  have hs0 : 0 ≤ S-s := by linarith [hs.2]
  have hs1 : 0 ≤ S+s := by linarith [hs.1]
  have h0 := sinh_div_le_exp_sub (show 0 < 2*k*S by positivity)
    (mul_nonneg hk.le hs0) (show k*(S-s) ≤ 2*k*S by nlinarith [hs.1])
  have h1 := sinh_div_le_exp_sub (show 0 < 2*k*S by positivity)
    (mul_nonneg hk.le hs1) (show k*(S+s) ≤ 2*k*S by nlinarith [hs.2])
  have he0 : Real.exp (k*(S-s)-2*k*S) ≤ Real.exp (-k*δ) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.1])
  have he1 : Real.exp (k*(S+s)-2*k*S) ≤ Real.exp (-k*δ) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.2])
  unfold flatBoundaryCorrection
  rw [add_div,mul_div_assoc,mul_div_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h0.trans he0) (abs_nonneg a))
    (mul_le_mul_of_nonneg_left (h1.trans he1) (abs_nonneg b))).trans_eq (by ring)

theorem abs_flatGreenBoundaryCorrection_interior_decay {k S δ s : ℝ}
    (hk : 0 < k) (hS : 0 < S) (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) (q : ℝ →ᵇ ℝ) :
    |flatBoundaryCorrection k S (wholeLineFlatGreen k q (-S)) (wholeLineFlatGreen k q S) s| ≤
      (2*‖q‖/k^2)*Real.exp (-k*δ) := by
  apply (abs_flatBoundaryCorrection_interior_decay hk hS hδ hs _ _).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (add_le_add (abs_wholeLineFlatGreen_le hk q (-S))
    (abs_wholeLineFlatGreen_le hk q S)).trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
