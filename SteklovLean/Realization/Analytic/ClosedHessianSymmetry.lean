module

public import SteklovLean.Realization.Analytic.PoissonClosedHessianBoundaryReading

@[expose] public section

/-! Symmetry of the genuine boundary Hessian, obtained from interior
symmetry and continuity along an outward radial segment. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_666a5ff8_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePoissonClosedHessian_symm {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (p : ℝ×ℝ) (hp : p∈closedPhysicalCircleExterior R) (v w : ℝ×ℝ) :
    holePoissonClosedHessian R f p v w=holePoissonClosedHessian R f p w v := by
  let m := fun t : HoleClosedRadialInterval => t.val • p
  have hm : Continuous m := continuous_subtype_val.smul continuous_const
  have hnorm (t : HoleClosedRadialInterval) :
      ‖Complex.equivRealProdCLM.symm (m t)‖=t.val*‖Complex.equivRealProdCLM.symm p‖ := by
    change ‖Complex.equivRealProdCLM.symm (t.val • p)‖=_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by have h := t.property.1; linarith)]
  have hmap (t : HoleClosedRadialInterval) : m t∈closedPhysicalCircleExterior R := by
    change R≤‖Complex.equivRealProdCLM.symm (m t)‖
    rw [hnorm]
    exact (show R≤‖Complex.equivRealProdCLM.symm p‖ from hp).trans
      (le_mul_of_one_le_left (norm_nonneg _) t.property.1)
  have hH : Continuous (fun t => holePoissonClosedHessian R f (m t)) :=
    (continuousOn_holePoissonClosedHessian hR hα hα1 f).comp_continuous hm hmap
  have hF := (hH.clm_apply (continuous_const : Continuous (fun _ : HoleClosedRadialInterval => v))).clm_apply
    (continuous_const : Continuous (fun _ : HoleClosedRadialInterval => w))
  have hG := (hH.clm_apply (continuous_const : Continuous (fun _ : HoleClosedRadialInterval => w))).clm_apply
    (continuous_const : Continuous (fun _ : HoleClosedRadialInterval => v))
  have he (t : HoleClosedRadialInterval) (ht : 1<t.val) :
      holePoissonClosedHessian R f (m t) v w=holePoissonClosedHessian R f (m t) w v := by
    have htR : R<‖Complex.equivRealProdCLM.symm (m t)‖ := by
      rw [hnorm]
      have hp' : R≤‖Complex.equivRealProdCLM.symm p‖ := hp
      nlinarith
    rw [holePoissonClosedHessian_interior f (m t) htR]
    have hc : ContDiffAt ℝ 2 (holeCartesianPoissonValue R f.val.1) (m t) :=
      (contDiffOn_holeCartesianPoisson_closedExterior hR hα hα1 f).contDiffAt
        (closedPhysicalCircleExterior_mem_nhds htR)
    exact (hc.isSymmSndFDerivAt (by norm_num)).eq v w
  have h := continuous_closedRadial_eq _ _ hF hG he ⟨1,by norm_num⟩
  simpa only [m,one_smul] using h

theorem norm_bilinear_prod_le_four_mul
    (H : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ) {C : ℝ} (hC : 0≤C)
    (h00 : |H (1,0) (1,0)|≤C) (h01 : |H (1,0) (0,1)|≤C)
    (h10 : |H (0,1) (1,0)|≤C) (h11 : |H (0,1) (0,1)|≤C) :
    ‖H‖≤4*C := by
  apply H.opNorm_le_bound₂ (by positivity)
  intro v w
  have hv : v=v.1 • ((1,0) : ℝ×ℝ)+v.2 • ((0,1) : ℝ×ℝ) := by ext <;> simp
  have hw : w=w.1 • ((1,0) : ℝ×ℝ)+w.2 • ((0,1) : ℝ×ℝ) := by ext <;> simp
  have he : H v w=v.1*w.1*H (1,0) (1,0)+v.1*w.2*H (1,0) (0,1)+
      v.2*w.1*H (0,1) (1,0)+v.2*w.2*H (0,1) (0,1) := by
    conv_lhs => rw [hv,hw]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hv1 : |v.1|≤‖v‖ := norm_fst_le v
  have hv2 : |v.2|≤‖v‖ := norm_snd_le v
  have hw1 : |w.1|≤‖w‖ := norm_fst_le w
  have hw2 : |w.2|≤‖w‖ := norm_snd_le w
  rw [Real.norm_eq_abs,he]
  calc
    _ ≤ |v.1*w.1*H (1,0) (1,0)|+|v.1*w.2*H (1,0) (0,1)|+
        |v.2*w.1*H (0,1) (1,0)|+|v.2*w.2*H (0,1) (0,1)| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))) (le_refl _))
    _ ≤ ‖v‖*‖w‖*C+‖v‖*‖w‖*C+‖v‖*‖w‖*C+‖v‖*‖w‖*C := by
      simp only [abs_mul]
      gcongr
    _ = 4*C*‖v‖*‖w‖ := by ring

end Steklov.Realization.Analytic
