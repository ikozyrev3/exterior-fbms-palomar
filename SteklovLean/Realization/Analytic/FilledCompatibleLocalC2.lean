module

public import SteklovLean.Realization.Analytic.FilledCylinderUnitTensorReadings

@[expose] public section

/-! Local C2 regularity and directional second derivatives follow from
all six compatibility edges of the actual filled Holder jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_7aba3ff0_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (θ : ℝ)

theorem contDiffOn_filledUnitHeight :
    ContDiffOn ℝ 2 (filledUnitCoordinateLift U θ 0) (Ioi a ×ˢ (univ : Set ℝ)) := by
  apply contDiffOn_two_of_continuous_coordinate_seconds (isOpen_Ioi.prod isOpen_univ)
    (continuous_filledUnitCoordinateLift U θ 3).continuousOn
    (continuous_filledUnitCoordinateLift U θ 4).continuousOn
    (continuous_filledUnitCoordinateLift U θ 4).continuousOn
    (continuous_filledUnitCoordinateLift U θ 5).continuousOn
  · intro p hp; exact filledUnitCoordinateLift_radial U θ 0 hp.1
  · intro p hp; exact filledUnitCoordinateLift_angular U θ 0 p
  · intro p hp; exact filledUnitCoordinateLift_radial U θ 1 hp.1
  · intro p hp; exact filledUnitCoordinateLift_angular U θ 1 p
  · intro p hp; exact filledUnitCoordinateLift_radial U θ 2 hp.1
  · intro p hp; exact filledUnitCoordinateLift_angular U θ 2 p

theorem contDiffAt_filledUnitHeight {p : ℝ × ℝ} (hp : a<p.1) :
    ContDiffAt ℝ 2 (filledUnitCoordinateLift U θ 0) p :=
  (contDiffOn_filledUnitHeight U θ).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)


theorem filledUnitHeight_second_fderiv_apply {p : ℝ × ℝ} (hp : a<p.1) (v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ (filledUnitCoordinateLift U θ 0) q v) p w=
      filledUnitCoordinateLift U θ 3 p*w.1*v.1+
      filledUnitCoordinateLift U θ 4 p*(w.2*v.1+w.1*v.2)+
      filledUnitCoordinateLift U θ 5 p*w.2*v.2 := by
  have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    (hasFDerivAt_filledUnit_fderiv U θ hp)
  change HasFDerivAt (fun q => fderiv ℝ (filledUnitCoordinateLift U θ 0) q v) _ p at h
  rw [h.fderiv]
  change realCoordinateHessian _ _ _ w v=_
  rw [realCoordinateHessian_apply]
  ring

end Steklov.Realization.Analytic
