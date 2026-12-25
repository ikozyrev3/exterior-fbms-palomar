module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.HoleSeedExteriorHessianHolder
public import SteklovLean.Realization.Analytic.PeriodizedClosedGradient
public import SteklovLean.Realization.Analytic.PeriodizedSeedExteriorHessianBound
public import SteklovLean.Realization.Analytic.PeriodizedSeedHessianCommonStrip
public import SteklovLean.Realization.Analytic.PeriodizedTransitionLowerBounds

@[expose] public section

/-! Genuine Holder control of the FULL actual periodized Cartesian Hessian
for all exterior pairs, with common four-term control near and sup control far. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_9f64be1b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeCartesianPeriodizedValue_all_exterior_hessian_holder :
    ∃ Ks Kh : ℝ, 0≤Ks ∧ 0≤Kh ∧ ∀ {L R b : ℝ}, 3≤L → 0<R → 2*R<1 → R<b →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ p q : ℂ,
      (∀ m : ℤ, b≤‖p+(((m : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      (∀ m : ℤ, b≤‖q+(((m : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)
      ‖fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM p)-
        fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM q)‖≤
        (4*C+8*M)*dist p q^(α : ℝ) := by
  obtain ⟨Ks,hKs,hsup⟩ := holeCartesianPeriodizedValue_all_exterior_hessian_bound
  obtain ⟨Kh,hKh,hholder⟩ := holeFixedCutoff_all_exterior_actual_hessian_holder
  refine ⟨Ks,Kh,hKs,hKh,?_⟩
  intro L R b hL hR hsmall hb α hα hα1 f hf p q hp hq c C M
  have hb0 := hR.trans hb
  have hc0 : 0<c := lt_min hb0 (by norm_num)
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hM : 0≤M := by dsimp only [M]; positivity
  have hread (z : ℂ) (m : ℤ) : Complex.equivRealProdCLM (z+(((m : ℝ)*L : ℝ) : ℂ)*Complex.I)=
      Complex.equivRealProdCLM z+(0,(m : ℝ)*L) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      complex_vertical_shift_cartesian L m (Complex.equivRealProdCLM z)
  have hp' (m : ℤ) : b≤‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM p+(0,(m : ℝ)*L))‖ := by
    rw [← hread p m,ContinuousLinearEquiv.symm_apply_apply]
    exact hp m
  have hq' (m : ℤ) : b≤‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM q+(0,(m : ℝ)*L))‖ := by
    rw [← hread q m,ContinuousLinearEquiv.symm_apply_apply]
    exact hq m
  by_cases hnear : dist p q≤1
  · obtain ⟨n,hn0,hn1⟩ := exists_vertical_fundamental_strip_shift (by linarith : 0<L) p
    let t : ℂ := (((n : ℝ)*L : ℝ) : ℂ)*Complex.I
    have ha : |(q+t).im-(p+t).im|≤1 := by
      have h := Complex.abs_im_le_norm (q-p)
      have hd : ‖q-p‖≤1 := by simpa only [← dist_eq_norm,dist_comm] using hnear
      simpa only [Complex.add_im,add_sub_add_right_eq_sub,Complex.sub_im] using h.trans hd
    have hq0 : -1≤(q+t).im := by
      have h := neg_le_abs ((q+t).im-(p+t).im)
      change 0≤(p+t).im at hn0
      linarith
    have hq1 : (q+t).im≤L+1 := by
      have h := le_abs_self ((q+t).im-(p+t).im)
      change (p+t).im≤L at hn1
      linarith
    have hfp := holeCartesianPeriodizedValue_hessian_four_sum hL hR f (Complex.equivRealProdCLM p) n
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using (show -1≤(p+t).im by linarith))
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using (show (p+t).im≤L+1 by linarith))
      (fun m => hb.trans_le (hp' m))
    have hfq := holeCartesianPeriodizedValue_hessian_four_sum hL hR f (Complex.equivRealProdCLM q) n
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hq0)
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hq1) (fun m => hb.trans_le (hq' m))
    let s := Finset.Icc (-2 : ℤ) 1
    have hj (j : ℤ) :
        ‖fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (Complex.equivRealProdCLM p+(0,((n+j : ℤ) : ℝ)*L))-
          fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (Complex.equivRealProdCLM q+(0,((n+j : ℤ) : ℝ)*L))‖≤
          C*dist p q^(α : ℝ) := by
      have h := hholder hR hsmall hb hα hα1 f hf
        (p+(((((n+j : ℤ) : ℝ)*L : ℝ) : ℂ))*Complex.I)
        (q+(((((n+j : ℤ) : ℝ)*L : ℝ) : ℂ))*Complex.I) (hp (n+j)) (hq (n+j))
      simpa only [hread,dist_add_right] using h
    have hs : (s.card : ℝ)=4 := by norm_num [s,Int.toNat]
    have hfour : ‖fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM p)-
        fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM q)‖≤4*(C*dist p q^(α : ℝ)) := by
      rw [hfp,hfq,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j∈s, ‖fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (Complex.equivRealProdCLM p+(0,((n+j : ℤ) : ℝ)*L))-
            fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (Complex.equivRealProdCLM q+(0,((n+j : ℤ) : ℝ)*L))‖ := norm_sum_le _ _
        _ ≤ ∑ _j∈s,C*dist p q^(α : ℝ) := Finset.sum_le_sum (fun j _ => hj j)
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hs]
    have hpos := mul_nonneg hM (Real.rpow_nonneg (dist_nonneg : 0≤dist p q) (α : ℝ))
    exact hfour.trans (by nlinarith only [hpos])
  · have hps := (hsup hL hR hsmall hb hα hα1 f hf (Complex.equivRealProdCLM p) hp').2
    have hqs := (hsup hL hR hsmall hb hα hα1 f hf (Complex.equivRealProdCLM q) hq').2
    have hn := (norm_sub_le
      (fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM p))
      (fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM q))).trans (add_le_add hps hqs)
    have hpow := Real.one_le_rpow (le_of_not_ge hnear) α.coe_nonneg
    have hscale := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ)≤8) hM) hpow
    have hcoeff : 8*M≤4*C+8*M := by nlinarith only [hC]
    have hh : ‖fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM p)-
        fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM q)‖≤8*M :=
      hn.trans_eq (by ring)
    exact hh.trans (hscale.trans (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg dist_nonneg _)))


end Steklov.Realization.Analytic
