module

public import SteklovLean.Realization.Analytic.CartesianHessianProduct
public import SteklovLean.Realization.Analytic.CutoffClosedHessian

@[expose] public section

/-! The actual fixed cutoff is a Cartesian product. Its true Hessian
includes the two first-derivative terms and the second cutoff derivative. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_9fd0c7c3_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeCartesianCutoffMultiplier (p : ℝ×ℝ) : ℝ :=
  filledRadialCutoffProfile ‖Complex.equivRealProdCLM.symm p‖

theorem holeCartesianCutoffMultiplier_polar {r : ℝ} (hr : 0<r) (x : ℝ) :
    holeCartesianCutoffMultiplier (realPolarPoint r x)=filledRadialCutoffProfile r := by
  rw [holeCartesianCutoffMultiplier,complex_encode_realPolarPoint,norm_polarComplexBase hr]

theorem holeCartesianCutoffMultiplier_bound (p : ℝ×ℝ) :
    |holeCartesianCutoffMultiplier p|≤1 := by
  unfold holeCartesianCutoffMultiplier
  rw [abs_of_nonneg filledRadialCutoffProfile.nonneg]
  exact filledRadialCutoffProfile.le_one

theorem contDiffAt_holeCartesianCutoffMultiplier (p : ℝ×ℝ)
    (hp : Complex.equivRealProdCLM.symm p≠0) :
    ContDiffAt ℝ 2 holeCartesianCutoffMultiplier p :=
  (filledRadialCutoffProfile.contDiff : ContDiff ℝ 2 _).contDiffAt.comp p
    ((contDiffAt_norm ℝ hp).comp p Complex.equivRealProdCLM.symm.contDiff.contDiffAt)

theorem holeCartesianFixedCutoffValue_eq_product (R : ℝ) (F : C(AddCircle (2*Real.pi),ℝ)) :
    holeCartesianFixedCutoffValue R F=
      (fun p => holeCartesianCutoffMultiplier p*holeCartesianPoissonValue R F p) := by
  funext p
  by_cases hz : Complex.equivRealProdCLM.symm p=0
  · have hp : p=(0,0) := by
      apply Complex.equivRealProdCLM.symm.injective
      exact hz
    rw [hp]
    change polarScalarCartesian _ (0,0)=_ * polarScalarCartesian _ (0,0)
    rw [polarScalarCartesian_zero,polarScalarCartesian_zero,mul_zero]
  · let z := Complex.equivRealProdCLM.symm p
    have hr : 0<‖z‖ := norm_pos_iff.mpr hz
    have he : realPolarPoint ‖z‖ z.arg=p := by
      apply Prod.ext
      · exact Complex.norm_mul_cos_arg z
      · exact Complex.norm_mul_sin_arg z
    rw [← he,holeCartesianFixedCutoffValue_polar R F hr,
      holeCartesianPoissonValue_polar R F hr,holeCartesianCutoffMultiplier_polar hr]
    rfl

theorem holeFixedCutoffClosedHessian_product_eq {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (p : ℝ×ℝ) (hp : R<‖Complex.equivRealProdCLM.symm p‖) :
    holeFixedCutoffClosedHessian R f p=
      (holeCartesianCutoffMultiplier p • fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue R f.val.1)) p+
        (fderiv ℝ holeCartesianCutoffMultiplier p).smulRight (fderiv ℝ (holeCartesianPoissonValue R f.val.1) p))+
      (holeCartesianPoissonValue R f.val.1 p • fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) p+
        (fderiv ℝ (holeCartesianPoissonValue R f.val.1) p).smulRight (fderiv ℝ holeCartesianCutoffMultiplier p)) := by
  have hz : Complex.equivRealProdCLM.symm p≠0 := norm_pos_iff.mp (hR.trans hp)
  have hu := (contDiffOn_holeCartesianPoisson_closedExterior hR hα hα1 f).contDiffAt
    (closedPhysicalCircleExterior_mem_nhds hp)
  unfold holeFixedCutoffClosedHessian
  rw [fderivWithin_fderivWithin_eq_of_mem_nhds (closedPhysicalCircleExterior_mem_nhds hp),
    holeCartesianFixedCutoffValue_eq_product]
  exact second_fderiv_mul_eq (contDiffAt_holeCartesianCutoffMultiplier p hz) hu

theorem holeFixedCutoffClosedHessian_product_bound {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (p : ℝ×ℝ) (hp : R<‖Complex.equivRealProdCLM.symm p‖) :
    ‖holeFixedCutoffClosedHessian R f p‖≤‖holePoissonClosedHessian R f p‖+
      2*‖fderiv ℝ holeCartesianCutoffMultiplier p‖*‖fderiv ℝ (holeCartesianPoissonValue R f.val.1) p‖+
      |holeCartesianPoissonValue R f.val.1 p| *‖fderiv ℝ (fderiv ℝ holeCartesianCutoffMultiplier) p‖ := by
  have hz : Complex.equivRealProdCLM.symm p≠0 := norm_pos_iff.mp (hR.trans hp)
  have hu := (contDiffOn_holeCartesianPoisson_closedExterior hR hα hα1 f).contDiffAt
    (closedPhysicalCircleExterior_mem_nhds hp)
  unfold holeFixedCutoffClosedHessian
  rw [fderivWithin_fderivWithin_eq_of_mem_nhds (closedPhysicalCircleExterior_mem_nhds hp),
    holeCartesianFixedCutoffValue_eq_product,holePoissonClosedHessian_interior f p hp]
  exact (norm_second_fderiv_mul_le (contDiffAt_holeCartesianCutoffMultiplier p hz) hu).trans
    (add_le_add (add_le_add (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (holeCartesianCutoffMultiplier_bound p) (norm_nonneg _))
      (le_refl _)) (le_refl _))

end Steklov.Realization.Analytic
