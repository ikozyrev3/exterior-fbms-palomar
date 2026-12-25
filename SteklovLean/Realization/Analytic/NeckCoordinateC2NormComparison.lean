module

public import SteklovLean.Realization.Analytic.Holder.Source
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields
public import SteklovLean.Realization.Analytic.NeckPhysicalJetNorm

@[expose] public section

/-! Uniform comparison of the coordinate-component C2 size with the actual
operator norms of linear and symmetric bilinear forms, including the norm
of their genuine off-diagonal Holder difference quotient. -/
noncomputable section
open scoped NNReal BigOperators
namespace Steklov.Realization.Analytic.Neck
open Holder
variable {X : Type*} [MetricSpace X] {α : ℝ≥0}

def coordinateComponentC2Size (r : ℝ) (F : Fin 6 → Source X α) : ℝ :=
  (∑ j : Fin 6, r^(neckCoordinateOrder j)*‖values (F j)‖)+
    ∑ j : Fin 3, r^((2 : ℝ)+(α : ℝ))*‖quotient (F (neckSecondCoordinateIndex j))‖

def coordinateTensorC2Size (r : ℝ) (F : Fin 6 → Source X α) : ℝ :=
  ‖values (F 0)‖+r*‖coordinateDifferentialField (values (F 1)) (values (F 2))‖+
    r^2*‖coordinateHessianField (values (F 3)) (values (F 4)) (values (F 5))‖+
    r^((2 : ℝ)+(α : ℝ))*‖coordinateHessianField (quotient (F 3)) (quotient (F 4)) (quotient (F 5))‖

theorem coordinateComponentC2Size_expand (r : ℝ) (F : Fin 6 → Source X α) :
    coordinateComponentC2Size r F=
      ‖values (F 0)‖+r*(‖values (F 1)‖+‖values (F 2)‖)+
      r^2*(‖values (F 3)‖+‖values (F 4)‖+‖values (F 5)‖)+
      r^((2 : ℝ)+(α : ℝ))*(‖quotient (F 3)‖+‖quotient (F 4)‖+‖quotient (F 5)‖) := by
  unfold coordinateComponentC2Size
  rw [Fin.sum_univ_six,Fin.sum_univ_three]
  change r^0*‖values (F 0)‖+r^1*‖values (F 1)‖+r^1*‖values (F 2)‖+
    r^2*‖values (F 3)‖+r^2*‖values (F 4)‖+r^2*‖values (F 5)‖+
    (r^((2 : ℝ)+(α : ℝ))*‖quotient (F 3)‖+r^((2 : ℝ)+(α : ℝ))*‖quotient (F 4)‖+
      r^((2 : ℝ)+(α : ℝ))*‖quotient (F 5)‖)=_
  simp only [pow_zero,pow_one,one_mul]
  ring

theorem coordinateTensorC2Size_le_twice_components {r : ℝ} (hr : 0<r) (F : Fin 6 → Source X α) :
    coordinateTensorC2Size r F≤2*coordinateComponentC2Size r F := by
  rw [coordinateComponentC2Size_expand]
  unfold coordinateTensorC2Size
  have hg := mul_le_mul_of_nonneg_left (norm_coordinateDifferentialField_le (values (F 1)) (values (F 2))) hr.le
  have hh := mul_le_mul_of_nonneg_left (norm_coordinateHessianField_le (values (F 3)) (values (F 4)) (values (F 5))) (sq_nonneg r)
  have hq := mul_le_mul_of_nonneg_left (norm_coordinateHessianField_le (quotient (F 3)) (quotient (F 4)) (quotient (F 5)))
    (Real.rpow_nonneg hr.le ((2 : ℝ)+(α : ℝ)))
  have h0 := norm_nonneg (values (F 0))
  have h1 := mul_nonneg hr.le (norm_nonneg (values (F 1)))
  have h2 := mul_nonneg hr.le (norm_nonneg (values (F 2)))
  have h3 := mul_nonneg (sq_nonneg r) (norm_nonneg (values (F 3)))
  have h5 := mul_nonneg (sq_nonneg r) (norm_nonneg (values (F 5)))
  have hq3 := mul_nonneg (Real.rpow_nonneg hr.le ((2 : ℝ)+(α : ℝ))) (norm_nonneg (quotient (F 3)))
  have hq5 := mul_nonneg (Real.rpow_nonneg hr.le ((2 : ℝ)+(α : ℝ))) (norm_nonneg (quotient (F 5)))
  nlinarith only [hg,hh,hq,h0,h1,h2,h3,h5,hq3,hq5]


end Steklov.Realization.Analytic.Neck
