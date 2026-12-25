module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorNorms

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! Genuine bounded continuous operator fields and Hessian difference
quotients, assembled from scalar Holder coordinates. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder
variable {X : Type*} [MetricSpace X]

abbrev CoordinateLinearForm := (ℝ × ℝ) →L[ℝ] ℝ
instance coordinateLinearNormedAddCommGroup : NormedAddCommGroup CoordinateLinearForm :=
  ContinuousLinearMap.toNormedAddCommGroup
instance coordinateLinearNormedSpace : NormedSpace ℝ CoordinateLinearForm :=
  ContinuousLinearMap.toNormedSpace
instance coordinateLinearFieldNorm : Norm (X →ᵇ CoordinateLinearForm) :=
  BoundedContinuousFunction.instNorm (β := CoordinateLinearForm)

abbrev CoordinateBilinearForm := (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)
instance coordinateBilinearNormedAddCommGroup : NormedAddCommGroup CoordinateBilinearForm :=
  ContinuousLinearMap.toNormedAddCommGroup
instance coordinateBilinearNormedSpace : NormedSpace ℝ CoordinateBilinearForm :=
  ContinuousLinearMap.toNormedSpace
instance coordinateBilinearFieldNorm : Norm (X →ᵇ CoordinateBilinearForm) :=
  BoundedContinuousFunction.instNorm (β := CoordinateBilinearForm)

def coordinateDifferentialField (a b : X →ᵇ ℝ) : X →ᵇ ((ℝ × ℝ) →L[ℝ] ℝ) :=
  a • BoundedContinuousFunction.const X (realCoordinateDifferential 1 0)+
    b • BoundedContinuousFunction.const X (realCoordinateDifferential 0 1)

theorem coordinateDifferentialField_apply (a b : X →ᵇ ℝ) (p : X) :
    coordinateDifferentialField a b p=realCoordinateDifferential (a p) (b p) := by
  apply ContinuousLinearMap.ext
  intro x
  change a p*(1*x.1+0*x.2)+b p*(0*x.1+1*x.2)=a p*x.1+b p*x.2
  ring

def coordinateHessianField (a b c : X →ᵇ ℝ) : X →ᵇ ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :=
  a • BoundedContinuousFunction.const X (realCoordinateHessian 1 0 0)+
    b • BoundedContinuousFunction.const X (realCoordinateHessian 0 1 0)+
    c • BoundedContinuousFunction.const X (realCoordinateHessian 0 0 1)

theorem coordinateHessianField_apply (a b c : X →ᵇ ℝ) (p : X) :
    coordinateHessianField a b c p=realCoordinateHessian (a p) (b p) (c p) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  change (a p*(realCoordinateHessian 1 0 0 x y)+b p*(realCoordinateHessian 0 1 0 x y))+
    c p*(realCoordinateHessian 0 0 1 x y)=realCoordinateHessian (a p) (b p) (c p) x y
  simp only [realCoordinateHessian_apply]
  ring

theorem norm_coordinateDifferentialField_le (a b : X →ᵇ ℝ) :
    ‖coordinateDifferentialField a b‖≤‖a‖+‖b‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  rw [coordinateDifferentialField_apply]
  exact (norm_realCoordinateDifferential_le _ _).trans (add_le_add (a.norm_coe_le_norm p) (b.norm_coe_le_norm p))

theorem norm_coordinateHessianField_le (a b c : X →ᵇ ℝ) :
    ‖coordinateHessianField a b c‖≤‖a‖+2*‖b‖+‖c‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  rw [coordinateHessianField_apply]
  exact (norm_realCoordinateHessian_le _ _ _).trans
    (add_le_add (add_le_add (a.norm_coe_le_norm p) (mul_le_mul_of_nonneg_left (b.norm_coe_le_norm p) (by norm_num))) (c.norm_coe_le_norm p))

theorem norm_fst_le_coordinateDifferentialField (a b : X →ᵇ ℝ) : ‖a‖≤‖coordinateDifferentialField a b‖ := by
  apply (BoundedContinuousFunction.norm_le (f := a) (norm_nonneg _)).mpr
  intro p
  exact (abs_fst_le_norm_realCoordinateDifferential _ _).trans
    (by simpa only [coordinateDifferentialField_apply] using (coordinateDifferentialField a b).norm_coe_le_norm p)

theorem norm_snd_le_coordinateDifferentialField (a b : X →ᵇ ℝ) : ‖b‖≤‖coordinateDifferentialField a b‖ := by
  apply (BoundedContinuousFunction.norm_le (f := b) (norm_nonneg _)).mpr
  intro p
  exact (abs_snd_le_norm_realCoordinateDifferential _ _).trans
    (by simpa only [coordinateDifferentialField_apply] using (coordinateDifferentialField a b).norm_coe_le_norm p)

theorem norm_radial_le_coordinateHessianField (a b c : X →ᵇ ℝ) : ‖a‖≤‖coordinateHessianField a b c‖ := by
  apply (BoundedContinuousFunction.norm_le (f := a) (norm_nonneg _)).mpr
  intro p
  exact (abs_radial_le_norm_realCoordinateHessian _ _ _).trans
    (by simpa only [coordinateHessianField_apply] using (coordinateHessianField a b c).norm_coe_le_norm p)

theorem norm_mixed_le_coordinateHessianField (a b c : X →ᵇ ℝ) : ‖b‖≤‖coordinateHessianField a b c‖ := by
  apply (BoundedContinuousFunction.norm_le (f := b) (norm_nonneg _)).mpr
  intro p
  exact (abs_mixed_le_norm_realCoordinateHessian _ _ _).trans
    (by simpa only [coordinateHessianField_apply] using (coordinateHessianField a b c).norm_coe_le_norm p)

theorem norm_angular_le_coordinateHessianField (a b c : X →ᵇ ℝ) : ‖c‖≤‖coordinateHessianField a b c‖ := by
  apply (BoundedContinuousFunction.norm_le (f := c) (norm_nonneg _)).mpr
  intro p
  exact (abs_angular_le_norm_realCoordinateHessian _ _ _).trans
    (by simpa only [coordinateHessianField_apply] using (coordinateHessianField a b c).norm_coe_le_norm p)


end Steklov.Realization.Analytic.Neck
