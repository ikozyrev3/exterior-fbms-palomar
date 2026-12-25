module

public import SteklovLean.Realization.Analytic.FilledPhysicalScaledPatch

@[expose] public section

/-! Pointwise values and the scaled gradient sum are controlled by the
actual full physical patch norm, not an assumed derivative bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalScaledPatchC2Norm_point_bounds (d : ℝ) {k r : ℝ}
    (hk : 0<k) (hr : 0≤r) (base : ℝ×ℝ) {α : ℝ≥0}
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (E : FilledC2HolderJet (filledDoublingA d) α)
    (z : filledDoublingComplexEndDomain d k base) (hz : z∈Z) :
    |values (filledPhysicalCoordinateSource d hk base 0 (E.val 0)) z|≤
      filledPhysicalScaledPatchC2Norm d hk base r Z E ∧
    r*(|values (filledPhysicalCoordinateSource d hk base 1 (E.val 1)) z|+
      |values (filledPhysicalCoordinateSource d hk base 1 (E.val 2)) z|)≤
      filledPhysicalScaledPatchC2Norm d hk base r Z E := by
  let Q := fun (i : Fin 6) (n : ℕ) => sourceRestriction Z
    (filledPhysicalCoordinateSource d hk base n (E.val i))
  let V := fun (i : Fin 6) (n : ℕ) => r^n*‖values (Q i n)‖
  let H := fun i : Fin 6 => r^2*r^(α : ℝ)*‖quotient (Q i 2)‖
  have h0 := (values (Q 0 0)).norm_coe_le_norm (⟨z,hz⟩ : Z)
  have h1 := (values (Q 1 1)).norm_coe_le_norm (⟨z,hz⟩ : Z)
  have h2 := (values (Q 2 1)).norm_coe_le_norm (⟨z,hz⟩ : Z)
  simp only [Real.norm_eq_abs] at h0 h1 h2
  have hV (i : Fin 6) (n : ℕ) : 0≤V i n := by dsimp only [V]; positivity
  have hH (i : Fin 6) : 0≤H i := by dsimp only [H]; positivity
  change _≤V 0 0+V 1 1+V 2 1+V 3 2+V 4 2+V 5 2+H 3+H 4+H 5 ∧
    _≤V 0 0+V 1 1+V 2 1+V 3 2+V 4 2+V 5 2+H 3+H 4+H 5
  have he0 : |values (filledPhysicalCoordinateSource d hk base 0 (E.val 0)) z|≤V 0 0 := by
    dsimp only [V]
    rw [pow_zero,one_mul]
    exact h0
  have he1 : r*|values (filledPhysicalCoordinateSource d hk base 1 (E.val 1)) z|≤V 1 1 := by
    exact (mul_le_mul_of_nonneg_left h1 hr).trans_eq (by dsimp only [V]; rw [pow_one])
  have he2 : r*|values (filledPhysicalCoordinateSource d hk base 1 (E.val 2)) z|≤V 2 1 := by
    exact (mul_le_mul_of_nonneg_left h2 hr).trans_eq (by dsimp only [V]; rw [pow_one])
  constructor
  · linarith [hV 1 1,hV 2 1,hV 3 2,hV 4 2,hV 5 2,hH 3,hH 4,hH 5]
  · linarith [hV 0 0,hV 3 2,hV 4 2,hV 5 2,hH 3,hH 4,hH 5]

end Steklov.Realization.Analytic
