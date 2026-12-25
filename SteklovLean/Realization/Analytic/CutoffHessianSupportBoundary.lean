module

public import SteklovLean.Realization.Analytic.PeriodizedTransitionHessianSup

@[expose] public section

/-! True cutoff Hessian vanishes also on the outer support circle,
by continuity of actual derivatives from the exterior zero region. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem holeFixedCutoffClosedHessian_zero_boundary {R : ℝ} (hR : 0<R) (hR1 : R<1)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ)
    (hp : ‖Complex.equivRealProdCLM.symm p‖=2) : holeFixedCutoffClosedHessian R f p=0 := by
  let m := fun t : HoleClosedRadialInterval => t.val • p
  have hm : Continuous m := continuous_subtype_val.smul continuous_const
  have hn (t : HoleClosedRadialInterval) : ‖Complex.equivRealProdCLM.symm (m t)‖=t.val*2 := by
    change ‖Complex.equivRealProdCLM.symm (t.val • p)‖=_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [t.property.1]),hp]
  have hreg (t : HoleClosedRadialInterval) :
      ContDiffAt ℝ 2 (holeCartesianFixedCutoffValue R f.val.1) (m t) := by
    have hc := contDiffAt_holeCartesianFixedCutoffValue_complex hR f
      (Complex.equivRealProdCLM.symm (m t)) (by rw [hn]; linarith [t.property.1])
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hc
  have hH : Continuous (fun t => fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (m t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (((hreg t).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuousAt_fderiv
      (by norm_num)).comp hm.continuousAt
  have heq : (fun t => holeFixedCutoffClosedHessian R f (m t))=
      (fun t : HoleClosedRadialInterval => fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (m t)) := by
    funext t
    exact fderivWithin_fderivWithin_eq_of_mem_nhds
      (closedPhysicalCircleExterior_mem_nhds (by rw [hn]; linarith [t.property.1]))
  have hc : Continuous (fun t => ‖holeFixedCutoffClosedHessian R f (m t)‖) := by
    have hfield : Continuous (fun t => holeFixedCutoffClosedHessian R f (m t)) := by
      rw [heq]
      exact hH
    exact hfield.norm
  have hz (t : HoleClosedRadialInterval) (ht : 1<t.val) : ‖holeFixedCutoffClosedHessian R f (m t)‖=0 := by
    rw [holeFixedCutoffClosedHessian_zero_outside hR1 f (m t) (by rw [hn]; linarith),norm_zero]
  have h := continuous_closedRadial_eq _ (fun _ => 0) hc continuous_const hz ⟨1,by norm_num⟩
  apply norm_eq_zero.mp
  simpa only [m,one_smul] using h

end Steklov.Realization.Analytic
