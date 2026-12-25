module

public import SteklovLean.Realization.Analytic.FilledPhysicalRestrictionNorm
public import SteklovLean.Realization.Analytic.FilledScaledPatchC2Norm

@[expose] public section

/-! Full physical Euclidean patch C2,alpha norm of genuine rescaled jets,
controlled by the cylinder norm on the exact image patch. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledPhysicalScaledPatchC2Norm (d : ℝ) {k : ℝ} (hk : 0<k) (base : ℝ×ℝ)
    (r : ℝ) {α : ℝ≥0} (Z : Set (filledDoublingComplexEndDomain d k base))
    (E : FilledC2HolderJet (filledDoublingA d) α) : ℝ :=
  let Q := fun (i : Fin 6) (n : ℕ) => sourceRestriction Z
    (filledPhysicalCoordinateSource d hk base n (E.val i))
  let V := fun (i : Fin 6) (n : ℕ) => r^n*‖values (Q i n)‖
  let H := fun i : Fin 6 => r^2*r^(α : ℝ)*‖quotient (Q i 2)‖
  V 0 0+V 1 1+V 2 1+V 3 2+V 4 2+V 5 2+H 3+H 4+H 5

theorem filledPhysicalScaledPatchC2Norm_le (d : ℝ) {k r : ℝ} (hk : 0<k)
    (hr : 0≤r) (base : ℝ×ℝ) {α : ℝ≥0}
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (E : FilledC2HolderJet (filledDoublingA d) α) :
    filledPhysicalScaledPatchC2Norm d hk base r Z E≤
      filledScaledPatchC2Norm (r/k) (filledDoublingPhysicalEndCylinderMap d k base '' Z) E := by
  let D := filledDoublingPhysicalEndCylinderMap d k base '' Z
  let Q := fun (i : Fin 6) (n : ℕ) => sourceRestriction Z
    (filledPhysicalCoordinateSource d hk base n (E.val i))
  have hV (i : Fin 6) (n : ℕ) :
      r^n*‖values (Q i n)‖≤‖(r/k)^n • values (sourceRestriction D (E.val i))‖ := by
    have hb := (filledPhysicalCoordinateSource_restriction_bounds d hk hr base n Z (E.val i)).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg hr hk.le) n)]
    exact hb
  have hH (i : Fin 6) : r^2*r^(α : ℝ)*‖quotient (Q i 2)‖≤
      (r/k)^2*(r/k)^(α : ℝ)*‖quotient (sourceRestriction D (E.val i))‖ :=
    (filledPhysicalCoordinateSource_restriction_bounds d hk hr base 2 Z (E.val i)).2
  unfold filledPhysicalScaledPatchC2Norm filledScaledPatchC2Norm
  dsimp only
  linarith [hV 0 0,hV 1 1,hV 2 1,hV 3 2,hV 4 2,hV 5 2,hH 3,hH 4,hH 5]

end Steklov.Realization.Analytic
