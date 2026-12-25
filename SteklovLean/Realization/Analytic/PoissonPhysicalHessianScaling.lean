module

public import SteklovLean.Realization.Analytic.HolePoissonCartesianHessianSources
public import SteklovLean.Realization.Analytic.PoissonCartesianScaling

@[expose] public section

/-! The SAME controlled physical annulus Sources are actual R^2-scaled
Cartesian Hessian entries for every physical R>0, not only R=1. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_c0e5620f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePhysicalCartesianHessianSource_actual {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (hr : 1<r.val) (x : ℝ) (i : Fin 3) :
    let H := fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue R f.val.1)) (R • realPolarPoint r.val x)
    values (holeClosedPhysicalCartesianHessianSource hR hα hα1 f i)
      (holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi))))=
      (![R^2*H (1,0) (1,0),R^2*H (1,0) (0,1),R^2*H (0,1) (0,1)] : Fin 3 → ℝ) i := by
  have hv := (holePhysicalSource_values hR (holeClosedCartesianHessianSources hα hα1 f i)
    (r,(x : AddCircle (2*Real.pi)))).trans
      (holeClosedCartesianHessianSources_actual hα hα1 f r hr x i)
  dsimp only
  unfold holeClosedPhysicalCartesianHessianSource
  rw [hv]
  fin_cases i
  · exact (holeCartesianPoisson_hessian_scale hR f (realPolarPoint r.val x) (1,0) (1,0)).symm
  · exact (holeCartesianPoisson_hessian_scale hR f (realPolarPoint r.val x) (1,0) (0,1)).symm
  · exact (holeCartesianPoisson_hessian_scale hR f (realPolarPoint r.val x) (0,1) (0,1)).symm


end Steklov.Realization.Analytic
