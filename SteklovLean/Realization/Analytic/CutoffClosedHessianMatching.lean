module

public import SteklovLean.Realization.Analytic.CutoffClosedHessian
public import SteklovLean.Realization.Analytic.PoissonClosedHessianBoundaryReading

@[expose] public section

/-! Actual closed-exterior cutoff Hessian continuity and equality with
Poisson THROUGH the closed unit circle, not only below radius one. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_534ca785_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem contDiffOn_holeCartesianFixedCutoff_closedExterior {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ContDiffOn ℝ 2 (holeCartesianFixedCutoffValue R f.val.1) (closedPhysicalCircleExterior R) := by
  intro p hp
  let z := Complex.equivRealProdCLM.symm p
  have he : realPolarPoint ‖z‖ z.arg=p := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  have hc := contDiffWithinAt_holeCartesianFixedCutoffValue_closed hR hp hα hα1 f z.arg
  rw [he] at hc
  exact hc

theorem continuousOn_holeFixedCutoffClosedHessian {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ContinuousOn (holeFixedCutoffClosedHessian R f) (closedPhysicalCircleExterior R) := by
  have hc := contDiffOn_holeCartesianFixedCutoff_closedExterior hR hα hα1 f
  have hs := uniqueDiffOn_closedPhysicalCircleExterior hR
  exact (hc.fderivWithin hs (by norm_num : (1:ℕ∞ω)+1≤2)).continuousOn_fderivWithin hs (by norm_num)

theorem holeFixedCutoffClosedHessian_eq_closed_unit {R : ℝ} (hR : 0<R) (hsmall : 2*R<1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (p : ℝ×ℝ) (hp : ‖Complex.equivRealProdCLM.symm p‖≤1) :
    holeFixedCutoffClosedHessian R f p=holePoissonClosedHessian R f p := by
  by_cases hlt : ‖Complex.equivRealProdCLM.symm p‖<1
  · exact holeFixedCutoffClosedHessian_eq f p hlt
  · have hp1 : ‖Complex.equivRealProdCLM.symm p‖=1 := le_antisymm hp (le_of_not_gt hlt)
    let m := fun t : HoleClosedRadialInterval => t.val⁻¹ • p
    have htpos (t : HoleClosedRadialInterval) : 0<t.val := by linarith [t.property.1]
    have hm : Continuous m := (continuous_subtype_val.inv₀ (fun t => (htpos t).ne')).smul continuous_const
    have hn (t : HoleClosedRadialInterval) : ‖Complex.equivRealProdCLM.symm (m t)‖=t.val⁻¹ := by
      change ‖Complex.equivRealProdCLM.symm (t.val⁻¹ • p)‖=_
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (htpos t)),hp1,mul_one]
    have hmap (t : HoleClosedRadialInterval) : m t∈closedPhysicalCircleExterior R := by
      have hl : (1:ℝ)/2≤t.val⁻¹ := by
        rw [← one_div]
        apply (le_div_iff₀ (htpos t)).mpr
        linarith [t.property.2]
      change R≤‖Complex.equivRealProdCLM.symm (m t)‖
      rw [hn]
      linarith
    have hC := (continuousOn_holeFixedCutoffClosedHessian hR hα hα1 f).comp_continuous hm hmap
    have hP := (continuousOn_holePoissonClosedHessian hR hα hα1 f).comp_continuous hm hmap
    have he (t : HoleClosedRadialInterval) (ht : 1<t.val) :
        ‖holeFixedCutoffClosedHessian R f (m t)-holePoissonClosedHessian R f (m t)‖=0 := by
      rw [holeFixedCutoffClosedHessian_eq f (m t) (by rw [hn]; exact inv_lt_one_of_one_lt₀ ht),sub_self,norm_zero]
    have hh := continuous_closedRadial_eq _ (fun _ => 0) (hC.sub hP).norm continuous_const he ⟨1,by norm_num⟩
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    simpa only [Pi.sub_apply,Function.comp_def,m,inv_one,one_smul] using hh

end Steklov.Realization.Analytic
