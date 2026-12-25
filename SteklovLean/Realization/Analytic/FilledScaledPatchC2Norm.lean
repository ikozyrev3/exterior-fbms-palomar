module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm
public import SteklovLean.Realization.Analytic.Holder.NonexpandingPullbackComponents

@[expose] public section

/-! An actual scaled C2,alpha patch norm, with suprema of all derivatives
and the three second-coordinate Holder seminorms. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledScaledPatchC2Norm {a : ℝ} {α : ℝ≥0} (h : ℝ)
    (D : Set (FilledCylinder a)) (E : FilledC2HolderJet a α) : ℝ :=
  let V := fun (i : Fin 6) (n : ℕ) => ‖h^n • values (sourceRestriction D (E.val i))‖
  let H := fun i : Fin 6 => h^2*h^(α : ℝ)*‖quotient (sourceRestriction D (E.val i))‖
  V 0 0+V 1 1+V 2 1+V 3 2+V 4 2+V 5 2+H 3+H 4+H 5

theorem filledScaledPatchC2Norm_le {a h A J : ℝ} {α : ℝ≥0}
    (E : FilledC2HolderJet a α) (D : Set (FilledCylinder a))
    (hh : 0≤h) (hA : 0≤A) (hJ : 0≤J)
    (hv : ∀ p∈D, |values (E.val 0) p|≤A)
    (hf : ∀ (i : Fin 2) p, p∈D →
      h*|values (E.val (⟨i.val+1,by omega⟩ : Fin 6)) p|≤6*A+13*J)
    (hs : ∀ (i : Fin 3) p, p∈D →
      h^2*|values (E.val (⟨i.val+3,by omega⟩ : Fin 6)) p|≤4*A+12*J)
    (hH : ∀ i : Fin 6, h^2*h^(α : ℝ)*‖quotient (E.val i)‖≤J) :
    filledScaledPatchC2Norm h D E≤25*A+65*J := by
  have hnorm (i : Fin 6) (n : ℕ) (B : ℝ) (hB : 0≤B)
      (hb : ∀ p∈D, h^n*|values (E.val i) p|≤B) :
      ‖h^n • values (sourceRestriction D (E.val i))‖≤B := by
    apply (BoundedContinuousFunction.norm_le hB).mpr
    intro p
    change ‖h^n*values (E.val i) p.val‖≤B
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hh n)]
    exact hb p.val p.property
  have h0 := hnorm 0 0 A hA (by simpa only [pow_zero,one_mul] using hv)
  have h1 := hnorm 1 1 (6*A+13*J) (by positivity) (by intro p hp; rw [pow_one]; exact hf 0 p hp)
  have h2 := hnorm 2 1 (6*A+13*J) (by positivity) (by intro p hp; rw [pow_one]; exact hf 1 p hp)
  have h3 := hnorm 3 2 (4*A+12*J) (by positivity) (hs 0)
  have h4 := hnorm 4 2 (4*A+12*J) (by positivity) (hs 1)
  have h5 := hnorm 5 2 (4*A+12*J) (by positivity) (hs 2)
  have hquot (i : Fin 6) : h^2*h^(α : ℝ)*‖quotient (sourceRestriction D (E.val i))‖≤J := by
    have hc : ‖quotient (sourceRestriction D (E.val i))‖≤‖quotient (E.val i)‖ :=
      norm_quotient_nonexpandingSourcePullback_le _ _ _
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (hH i)
  unfold filledScaledPatchC2Norm
  dsimp only
  linarith [hquot 3,hquot 4,hquot 5]

end Steklov.Realization.Analytic
