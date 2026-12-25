module

public import SteklovLean.Realization.Analytic.PeriodizedClosedHessian
public import SteklovLean.Realization.Analytic.PeriodizedSeedCutValues
public import SteklovLean.Realization.Analytic.PeriodizedTransitionHessian

@[expose] public section

/-! A common local FOUR-term Hessian formula on a widened fundamental
strip, so nearby observations use the SAME translates. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem verticalPeriodization_wide_strip_sum {L : ℝ} (hL : 3≤L) (f : ℂ→ℝ)
    (hf : ∀ z, 2≤‖z‖ → f z=0) (z : ℂ) (hz0 : -2≤z.im) (hz1 : z.im≤L+2) :
    verticalPeriodization L f z=∑ j∈Finset.Icc (-2 : ℤ) 1,f (z+(((j : ℝ)*L : ℝ) : ℂ)*Complex.I) := by
  apply tsum_eq_sum
  intro j hj
  have hj' : j≤-3 ∨ 2≤j := by
    by_contra h
    apply hj
    simp only [Finset.mem_Icc]
    omega
  apply hf
  have he : (z+(((j : ℝ)*L : ℝ) : ℂ)*Complex.I).im=z.im+(j : ℝ)*L := by simp
  have ha := Complex.abs_im_le_norm (z+(((j : ℝ)*L : ℝ) : ℂ)*Complex.I)
  rw [he] at ha
  rcases hj' with hj'|hj'
  · have hr : (j : ℝ)≤-3 := by exact_mod_cast hj'
    have hm := mul_le_mul_of_nonneg_right hr (by linarith : 0≤L)
    have hb := neg_le_abs (z.im+(j : ℝ)*L)
    linarith
  · have hr : (2 : ℝ)≤(j : ℝ) := by exact_mod_cast hj'
    have hm := mul_le_mul_of_nonneg_right hr (by linarith : 0≤L)
    have hb := le_abs_self (z.im+(j : ℝ)*L)
    linarith

theorem holeCartesianPeriodizedValue_local_four_sum_of_strip {L R : ℝ} (hL : 3≤L)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ) (n : ℤ)
    (hp0 : -1≤(Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im)
    (hp1 : (Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im≤L+1) :
    holeCartesianPeriodizedValue L R f =ᶠ[𝓝 p]
      (fun q => ∑ j∈Finset.Icc (-2 : ℤ) 1,
        holeCartesianFixedCutoffValue R f.val.1 (q+(0,((n+j : ℤ) : ℝ)*L))) := by
  have hc : Continuous (fun q : ℝ×ℝ =>
      (Complex.equivRealProdCLM.symm q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im) := by fun_prop
  have hlo : -2<(Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im := by linarith
  have hhi : (Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im<L+2 := by linarith
  filter_upwards [hc.continuousAt.eventually_const_lt hlo,hc.continuousAt.eventually_lt_const hhi] with q hq0 hq1
  unfold holeCartesianPeriodizedValue
  rw [← verticalPeriodization_int_shift L _ (Complex.equivRealProdCLM.symm q) n,
    verticalPeriodization_wide_strip_sum hL _ (fun z hz => holeCartesianFixedCutoffComplexValue_zero_closed f z hz)
      _ hq0.le hq1.le]
  apply Finset.sum_congr rfl
  intro j _
  have he : Complex.equivRealProdCLM.symm q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I+
      (((j : ℝ)*L : ℝ) : ℂ)*Complex.I=
      Complex.equivRealProdCLM.symm q+((((n+j : ℤ) : ℝ)*L : ℝ) : ℂ)*Complex.I := by push_cast; ring
  unfold holeCartesianFixedCutoffComplexValue
  rw [he,complex_vertical_shift_cartesian]

theorem holeCartesianPeriodizedValue_hessian_four_sum {L R : ℝ} (hL : 3≤L) (hR : 0<R)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ) (n : ℤ)
    (hp0 : -1≤(Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im)
    (hp1 : (Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im≤L+1)
    (hout : ∀ m : ℤ, R<‖Complex.equivRealProdCLM.symm (p+(0,(m : ℝ)*L))‖) :
    fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) p=
      ∑ j∈Finset.Icc (-2 : ℤ) 1,
        fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (p+(0,((n+j : ℤ) : ℝ)*L)) := by
  have he := holeCartesianPeriodizedValue_local_four_sum_of_strip (R:=R) hL f p n hp0 hp1
  let s := Finset.Icc (-2 : ℤ) 1
  let G := holeCartesianFixedCutoffValue R f.val.1
  let u := fun (j : ℤ) (q : ℝ×ℝ) => G (q+(0,((n+j : ℤ) : ℝ)*L))
  have hreg (j : ℤ) : ContDiffAt ℝ 2 (u j) p := by
    have h := contDiffAt_holeCartesianFixedCutoffValue_complex hR f
      (Complex.equivRealProdCLM.symm (p+(0,((n+j : ℤ) : ℝ)*L))) (hout (n+j))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.comp p (contDiffAt_id.add contDiffAt_const)
  rw [(he.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ),second_fderiv_fun_sum s u p (fun j _ => hreg j)]
  apply Finset.sum_congr rfl
  intro j _
  exact second_fderiv_translate G _ p

end Steklov.Realization.Analytic
