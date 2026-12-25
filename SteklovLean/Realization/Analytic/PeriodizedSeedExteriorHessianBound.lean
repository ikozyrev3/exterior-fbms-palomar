module

public import SteklovLean.Realization.Analytic.HoleSeedCartesianGradientBound
public import SteklovLean.Realization.Analytic.HoleSeedExteriorHessianBound
public import SteklovLean.Realization.Analytic.PeriodizedClosedHessian
public import SteklovLean.Realization.Analytic.PeriodizedTransitionHessian

@[expose] public section

/-! Genuine FULL Cartesian Hessian of the nonzero periodized seed at
arbitrary exterior observations. Four summands suffice locally at EVERY point. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter MeasureTheory
local instance localInstance_d8280257_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeCartesianPeriodizedValue_local_four_sum {L R : ℝ} (hL : 3≤L)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ) :
    ∃ n : ℤ, holeCartesianPeriodizedValue L R f =ᶠ[𝓝 p]
      (fun q => ∑ j∈Finset.Icc (-2 : ℤ) 1,
        holeCartesianFixedCutoffValue R f.val.1 (q+(0,((n+j : ℤ) : ℝ)*L))) := by
  obtain ⟨n,hn0,hn1⟩ := exists_vertical_fundamental_strip_shift (by linarith : 0<L)
    (Complex.equivRealProdCLM.symm p)
  refine ⟨n,?_⟩
  have hc : Continuous (fun q : ℝ×ℝ =>
      (Complex.equivRealProdCLM.symm q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im) := by fun_prop
  have hlo : -1<(Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im := by linarith
  have hhi : (Complex.equivRealProdCLM.symm p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im<L+1 := by linarith
  filter_upwards [hc.continuousAt.eventually_const_lt hlo,hc.continuousAt.eventually_lt_const hhi] with q hq0 hq1
  unfold holeCartesianPeriodizedValue
  rw [← verticalPeriodization_int_shift L _ (Complex.equivRealProdCLM.symm q) n,
    verticalPeriodization_strip_sum hL _
      (fun z hz => holeCartesianFixedCutoffComplexValue_zero_closed f z (by linarith)) _ hq0.le hq1.le]
  apply Finset.sum_congr rfl
  intro j _
  have he : Complex.equivRealProdCLM.symm q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I+
      (((j : ℝ)*L : ℝ) : ℂ)*Complex.I=
      Complex.equivRealProdCLM.symm q+((((n+j : ℤ) : ℝ)*L : ℝ) : ℂ)*Complex.I := by push_cast; ring
  unfold holeCartesianFixedCutoffComplexValue
  rw [he,complex_vertical_shift_cartesian]

theorem holeCartesianPeriodizedValue_all_exterior_hessian_bound :
    ∃ K : ℝ, 0≤K ∧ ∀ {L R b : ℝ}, 3≤L → 0<R → 2*R<1 → R<b →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ p : ℝ×ℝ,
      (∀ m : ℤ, b≤‖Complex.equivRealProdCLM.symm (p+(0,(m : ℝ)*L))‖) →
      ContDiffAt ℝ 2 (holeCartesianPeriodizedValue L R f) p ∧
      ‖fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) p‖≤
        4*(K*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)) := by
  obtain ⟨K,hK,hbound⟩ := holeFixedCutoff_all_exterior_actual_hessian_bound
  refine ⟨K,hK,?_⟩
  intro L R b hL hR hsmall hb α hα hα1 f hf p hout
  obtain ⟨n,he⟩ := holeCartesianPeriodizedValue_local_four_sum hL f p
  let s := Finset.Icc (-2 : ℤ) 1
  let G := holeCartesianFixedCutoffValue R f.val.1
  let u := fun (j : ℤ) (q : ℝ×ℝ) => G (q+(0,((n+j : ℤ) : ℝ)*L))
  have hreg (j : ℤ) : ContDiffAt ℝ 2 (u j) p := by
    have h := contDiffAt_holeCartesianFixedCutoffValue_complex hR f
      (Complex.equivRealProdCLM.symm (p+(0,((n+j : ℤ) : ℝ)*L))) (hb.trans_le (hout (n+j)))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.comp p (contDiffAt_id.add contDiffAt_const)
  have hfin : ContDiffAt ℝ 2 (fun q => ∑ j∈s,u j q) p := ContDiffAt.sum (fun j _ => hreg j)
  refine ⟨hfin.congr_of_eventuallyEq he,?_⟩
  rw [(he.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ),second_fderiv_fun_sum s u p (fun j _ => hreg j)]
  let M := K*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)
  have hj (j : ℤ) : ‖fderiv ℝ (fderiv ℝ (u j)) p‖≤M := by
    change ‖fderiv ℝ (fderiv ℝ (fun q => G (q+(0,((n+j : ℤ) : ℝ)*L)))) p‖≤M
    rw [second_fderiv_translate]
    have h := hbound hR hsmall hα hα1 f hf b hb
      (Complex.equivRealProdCLM.symm (p+(0,((n+j : ℤ) : ℝ)*L))) (hout (n+j))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  have hs : (s.card : ℝ)=4 := by norm_num [s,Int.toNat]
  calc
    _ ≤ ∑ j∈s, ‖fderiv ℝ (fderiv ℝ (u j)) p‖ := norm_sum_le _ _
    _ ≤ ∑ _j∈s,M := Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hs]

theorem holeCartesianPeriodizedValue_all_exterior_gradient_bound {L R b : ℝ}
    (hL : 3≤L) (hR : 0<R) (hb : R<b) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (p : ℝ×ℝ) (hout : ∀ m : ℤ, b≤‖Complex.equivRealProdCLM.symm (p+(0,(m : ℝ)*L))‖) :
    ‖fderiv ℝ (holeCartesianPeriodizedValue L R f) p‖≤4*holeSeedGradientBound α R b ‖f‖ := by
  obtain ⟨n,he⟩ := holeCartesianPeriodizedValue_local_four_sum hL f p
  let s := Finset.Icc (-2 : ℤ) 1
  let G := holeCartesianFixedCutoffValue R f.val.1
  let u := fun (j : ℤ) (q : ℝ×ℝ) => G (q+(0,((n+j : ℤ) : ℝ)*L))
  have hreg (j : ℤ) : DifferentiableAt ℝ (u j) p := by
    have h := contDiffAt_holeCartesianFixedCutoffValue_complex hR f
      (Complex.equivRealProdCLM.symm (p+(0,((n+j : ℤ) : ℝ)*L))) (hb.trans_le (hout (n+j)))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    exact (h.differentiableAt (by norm_num)).comp p (differentiableAt_id.add_const _)
  rw [he.fderiv_eq,fderiv_fun_sum (fun j _ => hreg j)]
  have hj (j : ℤ) : ‖fderiv ℝ (u j) p‖≤holeSeedGradientBound α R b ‖f‖ := by
    change ‖fderiv ℝ (fun q => G (q+(0,((n+j : ℤ) : ℝ)*L))) p‖≤_
    rw [fderiv_comp_add_right]
    have h := norm_fderiv_holeCartesianFixedCutoffValue_complex_le hR hα hα1 f hf
      (Complex.equivRealProdCLM.symm (p+(0,((n+j : ℤ) : ℝ)*L))) (hb.trans_le (hout (n+j)))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.trans (holeSeedGradientBound_radius_le hα hR.le (hR.trans hb) (hout (n+j)) (norm_nonneg f))
  have hs : (s.card : ℝ)=4 := by norm_num [s,Int.toNat]
  calc
    _ ≤ ∑ j∈s, ‖fderiv ℝ (u j) p‖ := norm_sum_le _ _
    _ ≤ ∑ _j∈s,holeSeedGradientBound α R b ‖f‖ := Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hs]

end Steklov.Realization.Analytic
