module

public import SteklovLean.Realization.Analytic.FilledPhysicalEndCylinderMap
public import SteklovLean.Realization.Analytic.FilledReflectedPatchEstimate
public import SteklovLean.Realization.Analytic.PhysicalCentreMeasureTransport

@[expose] public section

/-! Folding an auxiliary translated physical boundary patch preserves its
Euclidean observation radius about the ORIGINAL boundary centre and scale. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem norm_complex_fold_real (z : ℂ) : ‖(⟨|z.re|,z.im⟩ : ℂ)‖=‖z‖ := by
  simp only [Complex.norm_def,Complex.normSq_apply, ← pow_two, sq_abs]

theorem filledShiftedFold_physical_coordinates (d θ0 ℓ : ℝ) {k : ℝ} (hk : 0<k)
    (z : filledDoublingComplexEndDomain d k (filledDoublingA d+ℓ,θ0)) :
    physicalCentreMeasureCoordinates k (filledDoublingA d,θ0)
      ((filledShiftedFold (filledDoublingA d) ℓ
        (filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+ℓ,θ0) z)).1.val,
        θ0+z.val.im/k)=(⟨|z.val.re|,z.val.im⟩ : ℂ) := by
  apply Complex.ext
  · change k*(filledDoublingA d+|filledDoublingA d+ℓ+z.val.re/k-ℓ-filledDoublingA d|-
        filledDoublingA d)=|z.val.re|
    rw [show filledDoublingA d+ℓ+z.val.re/k-ℓ-filledDoublingA d=z.val.re/k by ring]
    rw [abs_div,abs_of_pos hk]
    field_simp
    <;> ring
  · change k*(θ0+z.val.im/k-θ0)=z.val.im
    field_simp
    <;> ring

theorem filledShiftedFold_physical_patch (d θ0 ℓ : ℝ) {k : ℝ} (hk : 0<k)
    (Z : Set (filledDoublingComplexEndDomain d k (filledDoublingA d+ℓ,θ0)))
    (hZ : ∀ z∈Z, ‖z.val‖≤1) :
    ∀ p∈filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+ℓ,θ0) '' Z,
      ∃ θ : ℝ, (θ : AddCircle (2*Real.pi))=(filledShiftedFold (filledDoublingA d) ℓ p).2 ∧
        ‖physicalCentreMeasureCoordinates k (filledDoublingA d,θ0)
          ((filledShiftedFold (filledDoublingA d) ℓ p).1.val,θ)‖≤1 := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := hp
  refine ⟨θ0+z.val.im/k,rfl,?_⟩
  rw [filledShiftedFold_physical_coordinates d θ0 ℓ hk z,norm_complex_fold_real]
  exact hZ z hz

end Steklov.Realization.Analytic
