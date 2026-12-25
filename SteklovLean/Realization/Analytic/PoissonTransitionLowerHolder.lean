module

public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound
public import SteklovLean.Realization.Analytic.PoissonTransitionGradientSources

@[expose] public section

/-! Actual transition value and full gradient Holder differences use
physical Euclidean point distance, with O(R) original-data coefficients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f3aa9169_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem unit_scaled_source_holder_bound {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (Q : Source X α) {B : ℝ} (hb : sourceScaledHolderNorm 1 Q≤B) (p q : X) :
    |values Q p-values Q q|≤B*dist p q^(α : ℝ) := by
  rw [sourceScaledHolderNorm_eq,Real.one_rpow,one_mul] at hb
  have hquot : ‖quotient Q‖≤B := by linarith [norm_nonneg (values Q)]
  exact (abs_values_sub_le_quotient_norm Q p q).trans
    (mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg dist_nonneg _))

def holeTransitionValueSource {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    Source (HolePhysicalAnnulus 1) α :=
  holePhysicalSource (by norm_num : (0:ℝ)<1)
    (holeClosedPoissonCoordinateSource hα hα1 (holeRestartPoissonData hR hR1 f) 0)

theorem holeTransitionValueSource_actual {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (x : ℝ) :
    values (holeTransitionValueSource hR hR1 hα hα1 f)
      (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))=
      holeCartesianPoissonValue R f.val.1 (realPolarPoint r.val x) := by
  unfold holeTransitionValueSource
  rw [holePhysicalSource_values,holeClosedPoissonCoordinateSource_reading,
    ← holeUnitPoisson_polar_value r.property.1 hα hα1 (holeRestartPoissonData hR hR1 f) x]
  apply (holeCartesianPoissonValue_restart hR hR1 f ?_).symm
  change 1≤‖Complex.equivRealProdCLM.symm (realPolarPoint r.val x)‖
  rw [complex_encode_realPolarPoint,norm_polarComplexBase (by linarith [r.property.1] : 0<r.val)]
  exact r.property.1

theorem holeTransitionValueSource_scaled_norm_le {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    sourceScaledHolderNorm 1 (holeTransitionValueSource hR hR1 hα hα1 f)≤
      (1+Real.pi^(α : ℝ))*(12*poissonC2HolderConstant α*R*‖f‖) := by
  have hP : 0≤poissonC2HolderConstant α :=
    (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  unfold holeTransitionValueSource
  apply (holePhysicalSource_scaled_norm_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_holeClosedPoissonCoordinateSource_le hα hα1 _ 0).trans
    ((mul_le_mul_of_nonneg_left (norm_holeRestartPoissonData_le hR hR1 hα1.le f hf) hP).trans_eq
      (by simp only [div_one]; ring))

theorem holePoissonTransition_value_holder {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (r s : HoleClosedRadialInterval) (x y : ℝ) :
    |holeCartesianPoissonValue R f.val.1 (realPolarPoint r.val x)-
      holeCartesianPoissonValue R f.val.1 (realPolarPoint s.val y)|≤
      ((1+Real.pi^(α : ℝ))*(12*poissonC2HolderConstant α*R*‖f‖))*
        dist (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (s,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
  rw [← holeTransitionValueSource_actual hR hR1 hα hα1 f r x,
    ← holeTransitionValueSource_actual hR hR1 hα hα1 f s y]
  exact unit_scaled_source_holder_bound _ (holeTransitionValueSource_scaled_norm_le hR hR1 hα hα1 f hf) _ _

theorem holePoissonTransition_gradient_holder {R : ℝ} (hR : 0<R) (hR1 : R<1) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (r s : HoleClosedRadialInterval) (x y : ℝ) :
    ‖fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint r.val x)-
      fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint s.val y)‖≤
      ((1+Real.pi^(α : ℝ))*(768*poissonC2HolderConstant α*R*‖f‖))*
        dist (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (s,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
  let T := fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint r.val x)-
    fderiv ℝ (holeCartesianPoissonValue R f.val.1) (realPolarPoint s.val y)
  have hc (i : Fin 2) := unit_scaled_source_holder_bound _
    (holeTransitionGradientSource_scaled_norm_le hR hR1 hα hα1 f hf i)
    (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))
    (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (s,(y : AddCircle (2*Real.pi))))
  have hc' (i : Fin 2) : |T (( ![(1,0),(0,1)] : Fin 2 → ℝ×ℝ) i)|≤
      ((1+Real.pi^(α : ℝ))*(384*poissonC2HolderConstant α*R*‖f‖))*
        dist (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (r,(x : AddCircle (2*Real.pi))))
          (holePhysicalAnnulusHomeomorph (by norm_num : (0:ℝ)<1) (s,(y : AddCircle (2*Real.pi))))^(α : ℝ) := by
    have h := hc i
    rw [holeTransitionGradientSource_actual hR hR1 hα hα1 f r x i,
      holeTransitionGradientSource_actual hR hR1 hα hα1 f s y i] at h
    exact h
  have he : T=realCoordinateDifferential (T (1,0)) (T (0,1)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v=v.1 • ((1,0) : ℝ×ℝ)+v.2 • ((0,1) : ℝ×ℝ) := by ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,smul_eq_mul]
    change v.1*T (1,0)+v.2*T (0,1)=T (1,0)*v.1+T (0,1)*v.2
    ring
  have hn : ‖T‖≤|T (1,0)|+|T (0,1)| :=
    (congrArg norm he).trans_le (norm_realCoordinateDifferential_le _ _)
  exact (hn.trans (add_le_add (hc' 0) (hc' 1))).trans_eq (by ring)

end Steklov.Realization.Analytic
