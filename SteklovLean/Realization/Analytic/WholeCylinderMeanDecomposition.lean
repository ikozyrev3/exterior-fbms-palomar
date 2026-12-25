module

public import SteklovLean.Realization.Analytic.Holder.CircleWeakFirst
public import SteklovLean.Realization.Analytic.WholeCylinderMeanProjection
public import SteklovLean.Realization.Analytic.WholeCylinderMeanZeroSchauder
import all SteklovLean.Realization.Analytic.WholeCylinderMeanZeroSchauder

@[expose] public section

/-! Angular mean decomposition preserves actual derivative edges. The
nonzero part of every compatible bounded jet satisfies the proved
mean-zero Schauder estimate, without a mean-zero assumption on the jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f2b9a0ae_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem wholeCylinderMeanProjection_radial_derivative {α : ℝ≥0}
    (u v : Source GlobalAngularCylinder α)
    (hd : ∀ (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values u (x,θ)) (values v (t,θ)) t)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) :
    HasDerivAt (fun x => values (wholeCylinderMeanProjectionCLM α u) (x,θ))
      (values (wholeCylinderMeanProjectionCLM α v) (t,θ)) t :=
  wholeCylinderSourceMoment_hasDerivAt u v hd false 0 t

theorem wholeCylinderMeanProjection_of_angular_derivative {α : ℝ≥0}
    (u v : Source GlobalAngularCylinder α)
    (hd : ∀ (t x : ℝ), HasDerivAt (fun y : ℝ => values u (t,(y : AddCircle (2*Real.pi))))
      (values v (t,(x : AddCircle (2*Real.pi)))) x) :
    wholeCylinderMeanProjectionCLM α v=0 := by
  apply source_ext
  intro p
  have he := angularMoment_first_coordinate_derivative (globalSourceAngularSlice u p.1)
    (globalSourceAngularSlice v p.1) (hd p.1) false 0
  change angularMoment (2*Real.pi) (globalSourceAngularSlice v p.1) false 0=0
  simpa only [Bool.false_eq_true,ite_false,Int.cast_zero,zero_mul] using he

theorem wholeCylinderMeanProjection_angular_derivative {α : ℝ≥0}
    (u v : Source GlobalAngularCylinder α)
    (hd : ∀ (t x : ℝ), HasDerivAt (fun y : ℝ => values u (t,(y : AddCircle (2*Real.pi))))
      (values v (t,(x : AddCircle (2*Real.pi)))) x) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => values (wholeCylinderMeanProjectionCLM α u) (t,(y : AddCircle (2*Real.pi))))
      (values (wholeCylinderMeanProjectionCLM α v) (t,(x : AddCircle (2*Real.pi)))) x := by
  rw [wholeCylinderMeanProjection_of_angular_derivative u v hd]
  change HasDerivAt (fun _ : ℝ => globalSourceMomentBounded u false 0 t) 0 x
  exact hasDerivAt_const x _

def wholeCylinderMeanCoordinates {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α) :
    Fin 6 → Source GlobalAngularCylinder α := fun i => wholeCylinderMeanProjectionCLM α (U i)

def wholeCylinderMeanZeroCoordinates {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α) :
    Fin 6 → Source GlobalAngularCylinder α := fun i => wholeCylinderMeanZeroPartCLM α (U i)

theorem wholeCylinderMean_decomposition {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α) :
    U=wholeCylinderMeanCoordinates U+wholeCylinderMeanZeroCoordinates U := by
  funext i
  change U i=wholeCylinderMeanProjectionCLM α (U i)+(U i-wholeCylinderMeanProjectionCLM α (U i))
  abel

theorem wholeCylinderMeanZeroCoordinates_laplacian {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α) :
    wholeCylinderSourceLaplacian (wholeCylinderMeanZeroCoordinates U)=
      wholeCylinderMeanZeroPartCLM α (wholeCylinderSourceLaplacian U) :=
  (map_add (wholeCylinderMeanZeroPartCLM α) (U 3) (U 5)).symm

section
variable {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α)
    (hR : ∀ (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
        (values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t)
    (hA : ∀ (i : Fin 3) (t x : ℝ),
      HasDerivAt (fun y : ℝ => values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1)
        (t,(y : AddCircle (2*Real.pi))))
        (values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(x : AddCircle (2*Real.pi)))) x)
include hR

theorem wholeCylinderMeanCoordinates_radial (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ) :
    HasDerivAt (fun x => values (wholeCylinderMeanCoordinates U
      (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
      (values (wholeCylinderMeanCoordinates U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t :=
  wholeCylinderMeanProjection_radial_derivative _ _ (hR i) θ t

theorem wholeCylinderMeanZeroCoordinates_radial (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ) :
    HasDerivAt (fun x => values (wholeCylinderMeanZeroCoordinates U
      (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
      (values (wholeCylinderMeanZeroCoordinates U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t := by
  exact (hR i θ t).sub (wholeCylinderMeanCoordinates_radial U hR i θ t)

include hA

omit hR in
theorem wholeCylinderMeanCoordinates_angular (i : Fin 3) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => values (wholeCylinderMeanCoordinates U
      (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1) (t,(y : AddCircle (2*Real.pi))))
      (values (wholeCylinderMeanCoordinates U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2)
        (t,(x : AddCircle (2*Real.pi)))) x :=
  wholeCylinderMeanProjection_angular_derivative _ _ (hA i) t x

omit hR in
theorem wholeCylinderMeanZeroCoordinates_angular (i : Fin 3) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => values (wholeCylinderMeanZeroCoordinates U
      (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1) (t,(y : AddCircle (2*Real.pi))))
      (values (wholeCylinderMeanZeroCoordinates U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2)
        (t,(x : AddCircle (2*Real.pi)))) x := by
  exact (hA i t x).sub (wholeCylinderMeanCoordinates_angular U hA i t x)

theorem wholeCylinder_nonzero_part_schauder_bound (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖wholeCylinderMeanZeroCoordinates U‖ ≤
      (4*wholeCylinderMeanZeroValueConstant α)*‖wholeCylinderSourceLaplacian U‖ := by
  have he := wholeCylinderMeanZero_schauder_norm_bound (wholeCylinderMeanZeroCoordinates U)
    (wholeCylinderMeanZeroCoordinates_radial U hR) (wholeCylinderMeanZeroCoordinates_angular U hA)
    hα hα1 (wholeCylinderMeanZeroPartCLM_zero_moments (U 0))
  rw [wholeCylinderMeanZeroCoordinates_laplacian] at he
  have hK := (wholeCylinderMeanZeroValueConstant_bounds α).1
  exact he.trans ((mul_le_mul_of_nonneg_left
    (norm_wholeCylinderMeanZeroPartCLM_apply_le (wholeCylinderSourceLaplacian U))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK)).trans_eq (by ring))

end
end Steklov.Realization.Analytic
