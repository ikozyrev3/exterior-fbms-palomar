module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryCorrection
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreenBounds

@[expose] public section

/-! True exponential damping of the homogeneous boundary first derivative on interior strips. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set

theorem cosh_div_sinh_le_exp_sub {L x : ℝ} (hL : 1 ≤ L) (hx : 0 ≤ x) :
    |Real.cosh x/Real.sinh L| ≤ 4*Real.exp (x-L) := by
  have hden : 0 < Real.sinh L := Real.sinh_pos_iff.mpr (by linarith)
  rw [abs_of_pos (div_pos (Real.cosh_pos x) hden),div_le_iff₀ hden]
  have he0 : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have he1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlower : Real.exp L/4 ≤ Real.sinh L := by rw [Real.sinh_eq]; linarith
  have hupper : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
    linarith
  have hm := mul_le_mul_of_nonneg_left hlower (show 0 ≤ 4*Real.exp (x-L) by positivity)
  have hc : Real.exp (x-L)*Real.exp L = Real.exp x := by rw [← Real.exp_add,sub_add_cancel]
  nlinarith only [hm,hc,hupper]

theorem abs_flatBoundaryCorrectionFirst_interior_decay {k S δ s : ℝ} (hk : 1 ≤ k) (hS : 1 ≤ S)
    (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) (a b : ℝ) :
    |flatBoundaryCorrectionFirst k S a b s| ≤ 4*k*(|a|+|b|)*Real.exp (-k*δ) := by
  have hk0 : 0 ≤ k := by linarith
  have hL : 1 ≤ 2*k*S := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (show 0 ≤ S-1 by linarith)]
  have h0 := cosh_div_sinh_le_exp_sub hL (show 0 ≤ k*(S-s) by apply mul_nonneg hk0; linarith [hs.2])
  have h1 := cosh_div_sinh_le_exp_sub hL (show 0 ≤ k*(S+s) by apply mul_nonneg hk0; linarith [hs.1])
  have he0 : 4*Real.exp (k*(S-s)-2*k*S) ≤ 4*Real.exp (-k*δ) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1])) (by norm_num)
  have he1 : 4*Real.exp (k*(S+s)-2*k*S) ≤ 4*Real.exp (-k*δ) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (by norm_num)
  unfold flatBoundaryCorrectionFirst
  rw [add_div,mul_div_assoc,mul_div_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg hk0]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h0.trans he0) (by positivity))
    (mul_le_mul_of_nonneg_left (h1.trans he1) (by positivity))).trans_eq (by ring)

theorem abs_flatGreenBoundaryCorrectionFirst_interior_decay {k S δ s : ℝ}
    (hk : 1 ≤ k) (hS : 1 ≤ S) (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) (q : ℝ →ᵇ ℝ) :
    |flatBoundaryCorrectionFirst k S (wholeLineFlatGreen k q (-S)) (wholeLineFlatGreen k q S) s| ≤
      (8*‖q‖/k)*Real.exp (-k*δ) := by
  have hk0 : 0 < k := by linarith
  apply (abs_flatBoundaryCorrectionFirst_interior_decay hk hS hδ hs _ _).trans
  calc
    _ ≤ 4*k*(‖q‖/k^2+‖q‖/k^2)*Real.exp (-k*δ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (abs_wholeLineFlatGreen_le hk0 q (-S))
        (abs_wholeLineFlatGreen_le hk0 q S)) (by positivity)) (Real.exp_pos _).le
    _ = _ := by field_simp; ring

end Steklov.Realization.Analytic.Neck
