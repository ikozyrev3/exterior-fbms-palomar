module

public import SteklovLean.Realization.Analytic.ClosedExteriorUniqueDiff
public import SteklovLean.Realization.Analytic.HolePoissonClosedCartesianRegularity
public import SteklovLean.Realization.Analytic.PoissonPhysicalHessianScaling

@[expose] public section

/-! Actual second derivatives within the genuine closed exterior domain:
continuous on the closed cut and equal to ordinary Hessians in the interior. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_78913b56_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem contDiffOn_holeCartesianPoisson_closedExterior {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ContDiffOn ℝ 2 (holeCartesianPoissonValue R f.val.1) (closedPhysicalCircleExterior R) := by
  intro p hp
  let z := Complex.equivRealProdCLM.symm p
  have he : realPolarPoint ‖z‖ z.arg=p := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  have hc := contDiffWithinAt_holeCartesianPoissonValue_closed hR hp hα hα1 f z.arg
  rw [he] at hc
  exact hc

def holePoissonClosedHessian {α : ℝ≥0} (R : ℝ) (f : CircleC2Jet α) :
    (ℝ×ℝ) → (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (holeCartesianPoissonValue R f.val.1) (closedPhysicalCircleExterior R))
    (closedPhysicalCircleExterior R)

theorem continuousOn_holePoissonClosedHessian {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ContinuousOn (holePoissonClosedHessian R f) (closedPhysicalCircleExterior R) := by
  have hc := contDiffOn_holeCartesianPoisson_closedExterior hR hα hα1 f
  have hs := uniqueDiffOn_closedPhysicalCircleExterior hR
  exact (hc.fderivWithin hs (by norm_num : (1 : ℕ∞ω)+1≤2)).continuousOn_fderivWithin hs (by norm_num)

theorem closedPhysicalCircleExterior_mem_nhds {R : ℝ} {p : ℝ×ℝ}
    (hp : R<‖Complex.equivRealProdCLM.symm p‖) : closedPhysicalCircleExterior R∈nhds p := by
  have ho : IsOpen {q : ℝ×ℝ | R<‖Complex.equivRealProdCLM.symm q‖} :=
    isOpen_lt continuous_const (Complex.equivRealProdCLM.symm.continuous.norm)
  exact Filter.mem_of_superset (ho.mem_nhds hp) (fun q hq => (show R<‖Complex.equivRealProdCLM.symm q‖ from hq).le)

theorem holePoissonClosedHessian_interior {R : ℝ} {α : ℝ≥0}
    (f : CircleC2Jet α) (p : ℝ×ℝ) (hp : R<‖Complex.equivRealProdCLM.symm p‖) :
    holePoissonClosedHessian R f p=fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue R f.val.1)) p :=
  fderivWithin_fderivWithin_eq_of_mem_nhds (closedPhysicalCircleExterior_mem_nhds hp)

theorem holePhysicalCartesianHessianSource_within_interior {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (hr : 1<r.val) (x : ℝ) (i : Fin 3) :
    let H := holePoissonClosedHessian R f (R • realPolarPoint r.val x)
    values (holeClosedPhysicalCartesianHessianSource hR hα hα1 f i)
      (holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi))))=
      (![R^2*H (1,0) (1,0),R^2*H (1,0) (0,1),R^2*H (0,1) (0,1)] : Fin 3 → ℝ) i := by
  have he : ‖Complex.equivRealProdCLM.symm (R • realPolarPoint r.val x)‖=R*r.val := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hR,complex_encode_realPolarPoint,
      norm_polarComplexBase (by linarith : 0<r.val) x]
  have hp : R<‖Complex.equivRealProdCLM.symm (R • realPolarPoint r.val x)‖ := by
    rw [he]
    nlinarith
  dsimp only
  rw [holePoissonClosedHessian_interior f _ hp]
  exact holePhysicalCartesianHessianSource_actual hR hα hα1 f r hr x i

end Steklov.Realization.Analytic
