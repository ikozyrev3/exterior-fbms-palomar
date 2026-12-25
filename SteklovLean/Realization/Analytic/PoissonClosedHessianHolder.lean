module

public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound
public import SteklovLean.Realization.Analytic.PoissonClosedHessianBoundaryReading

@[expose] public section

/-! Quantitative actual Cartesian Hessian-within bounds through the closed
physical cut, including all half-cut corner angles, for arbitrary R>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3f233e30_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holePoissonClosedScaledCartesianHessian {R : ℝ} {α : ℝ≥0}
    (f : CircleC2Jet α) (r x : ℝ) : Fin 3 → ℝ :=
  let H := holePoissonClosedHessian R f (R • realPolarPoint r x)
  ![R^2*H (1,0) (1,0),R^2*H (1,0) (0,1),R^2*H (0,1) (0,1)]

theorem holePoissonClosedScaledCartesianHessian_bound {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (x : ℝ) (i : Fin 3) :
    |holePoissonClosedScaledCartesianHessian (R := R) f r.val x i|≤
      65536*poissonC2HolderConstant α*‖f‖ := by
  have he := holePhysicalCartesianHessianSource_within_closed hR hα hα1 f r x i
  dsimp only at he
  unfold holeClosedPhysicalCartesianHessianSource at he
  rw [holePhysicalSource_values] at he
  exact (he ▸ abs_values_le_norm (holeClosedCartesianHessianSources hα hα1 f i)
    (r,(x : AddCircle (2*Real.pi)))) |>.trans (norm_holeClosedCartesianHessianSources_le hα hα1 f i)

theorem holePoissonClosedScaledCartesianHessian_euclidean_holder {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r s : HoleClosedRadialInterval) (x y : ℝ) (i : Fin 3) :
    R^(α : ℝ)*|holePoissonClosedScaledCartesianHessian (R := R) f r.val x i-
      holePoissonClosedScaledCartesianHessian (R := R) f s.val y i|≤
      ((1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α*‖f‖))*
        dist (holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph hR (s,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
  let Q := holeClosedPhysicalCartesianHessianSource hR hα hα1 f i
  let p := holePhysicalAnnulusHomeomorph hR (r,(x : AddCircle (2*Real.pi)))
  let q := holePhysicalAnnulusHomeomorph hR (s,(y : AddCircle (2*Real.pi)))
  have hp : values Q p=holePoissonClosedScaledCartesianHessian (R := R) f r.val x i :=
    holePhysicalCartesianHessianSource_within_closed hR hα hα1 f r x i
  have hq : values Q q=holePoissonClosedScaledCartesianHessian (R := R) f s.val y i :=
    holePhysicalCartesianHessianSource_within_closed hR hα hα1 f s y i
  have hb := holeClosedPhysicalCartesianHessianSource_scaled_norm_le hR hα hα1 f i
  rw [sourceScaledHolderNorm_eq] at hb
  have hquot : R^(α : ℝ)*‖quotient Q‖≤
      (1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α*‖f‖) := by
    linarith [norm_nonneg (values Q)]
  rw [← hp,← hq]
  calc
    _ ≤ R^(α : ℝ)*(‖quotient Q‖*dist p q^(α : ℝ)) :=
      mul_le_mul_of_nonneg_left (abs_values_sub_le_quotient_norm Q p q) (by positivity)
    _ = (R^(α : ℝ)*‖quotient Q‖)*dist p q^(α : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hquot (by positivity)

end Steklov.Realization.Analytic
