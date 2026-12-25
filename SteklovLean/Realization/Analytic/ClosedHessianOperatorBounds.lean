module

public import SteklovLean.Realization.Analytic.ClosedHessianSymmetry
public import SteklovLean.Realization.Analytic.PoissonClosedHessianHolder

@[expose] public section

/-! Full bilinear operator norm estimates for the actual closed Hessian. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_847bc74f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_symmetric_bilinear_prod_le_four_mul
    (H : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ) {C : ℝ} (hC : 0≤C)
    (hsym : ∀ v w, H v w=H w v)
    (hb : ∀ i : Fin 3, |(![H (1,0) (1,0),H (1,0) (0,1),H (0,1) (0,1)] : Fin 3 → ℝ) i|≤C) :
    ‖H‖≤4*C := by
  apply norm_bilinear_prod_le_four_mul H hC (hb 0) (hb 1) _ (hb 2)
  rw [hsym (0,1) (1,0)]
  exact hb 1

theorem scaledRealPolarPoint_mem_closedExterior {R : ℝ} (hR : 0<R)
    (r : HoleClosedRadialInterval) (x : ℝ) :
    R • realPolarPoint r.val x∈closedPhysicalCircleExterior R := by
  change R≤‖Complex.equivRealProdCLM.symm (R • realPolarPoint r.val x)‖
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hR,complex_encode_realPolarPoint,
    norm_polarComplexBase (by have ht := r.property.1; linarith : 0<r.val) x]
  exact le_mul_of_one_le_right hR.le r.property.1

theorem holePoissonClosedHessian_operator_bound {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (x : ℝ) :
    ‖R^2 • holePoissonClosedHessian R f (R • realPolarPoint r.val x)‖≤
      262144*poissonC2HolderConstant α*‖f‖ := by
  let H := R^2 • holePoissonClosedHessian R f (R • realPolarPoint r.val x)
  have hsym : ∀ v w, H v w=H w v := by
    intro v w
    change R^2 * holePoissonClosedHessian R f (R • realPolarPoint r.val x) v w=_
    rw [holePoissonClosedHessian_symm hR hα hα1 f _
      (scaledRealPolarPoint_mem_closedExterior hR r x) v w]
    rfl
  have hb (i : Fin 3) :
      |(![H (1,0) (1,0),H (1,0) (0,1),H (0,1) (0,1)] : Fin 3 → ℝ) i|≤
        65536*poissonC2HolderConstant α*‖f‖ := by
    exact holePoissonClosedScaledCartesianHessian_bound hR hα hα1 f r x i
  have hn := norm_symmetric_bilinear_prod_le_four_mul H
    ((abs_nonneg _).trans (hb 0)) hsym hb
  convert hn using 1 <;> ring

theorem holePoissonClosedHessian_operator_holder {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r s : HoleClosedRadialInterval) (x y : ℝ) :
    R^(α : ℝ)*‖R^2 • holePoissonClosedHessian R f (R • realPolarPoint r.val x)-
      R^2 • holePoissonClosedHessian R f (R • realPolarPoint s.val y)‖≤
      4*((1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α*‖f‖))*
        dist (holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph hR (s,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
  let H := R^(α : ℝ) • (R^2 • holePoissonClosedHessian R f (R • realPolarPoint r.val x)-
      R^2 • holePoissonClosedHessian R f (R • realPolarPoint s.val y))
  have hsym : ∀ v w, H v w=H w v := by
    intro v w
    change R^(α : ℝ)*(R^2*holePoissonClosedHessian R f (R • realPolarPoint r.val x) v w-
      R^2*holePoissonClosedHessian R f (R • realPolarPoint s.val y) v w)=_
    rw [holePoissonClosedHessian_symm hR hα hα1 f _
      (scaledRealPolarPoint_mem_closedExterior hR r x) v w,
      holePoissonClosedHessian_symm hR hα hα1 f _
      (scaledRealPolarPoint_mem_closedExterior hR s y) v w]
    rfl
  let C := ((1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α*‖f‖))*
    dist (holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi))))
      (holePhysicalAnnulusHomeomorph hR (s,(y : AddCircle (2*Real.pi))))^(α : ℝ)
  have hb (i : Fin 3) :
      |(![H (1,0) (1,0),H (1,0) (0,1),H (0,1) (0,1)] : Fin 3 → ℝ) i|≤C := by
    have hi := holePoissonClosedScaledCartesianHessian_euclidean_holder hR hα hα1 f r s x y i
    fin_cases i
    all_goals
      change |R^(α : ℝ)*(_-_)|≤C
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hR.le _)]
      exact hi
  have hn := norm_symmetric_bilinear_prod_le_four_mul H ((abs_nonneg _).trans (hb 0)) hsym hb
  dsimp only [H] at hn
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hR.le _)] at hn
  exact hn.trans_eq (by dsimp only [C]; ring)


end Steklov.Realization.Analytic
