module

public import SteklovLean.Realization.Analytic.FilledPhysicalScaledPatch
public import SteklovLean.Realization.Analytic.HolePhysicalCircleTrace

@[expose] public section

/-! Genuine Holder circle traces of all three physical second derivatives,
controlled by the actual full physical patch norm with an absolute factor. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalScaledPatchC2Norm_second_source_le (d : ℝ) {k R : ℝ}
    (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0}
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (E : FilledC2HolderJet (filledDoublingA d) α) (i : Fin 3) :
    R^2*sourceScaledHolderNorm R (sourceRestriction Z
      (filledPhysicalCoordinateSource d hk base 2 (E.val (⟨i.val+3,by omega⟩ : Fin 6))))≤
      filledPhysicalScaledPatchC2Norm d hk base R Z E := by
  let Q := fun (j : Fin 6) (n : ℕ) => sourceRestriction Z
    (filledPhysicalCoordinateSource d hk base n (E.val j))
  let V := fun (j : Fin 6) (n : ℕ) => R^n*‖values (Q j n)‖
  let H := fun j : Fin 6 => R^2*R^(α : ℝ)*‖quotient (Q j 2)‖
  let S := V 0 0+V 1 1+V 2 1+V 3 2+V 4 2+V 5 2+H 3+H 4+H 5
  have hV (j : Fin 6) (n : ℕ) : 0≤V j n := by dsimp only [V]; positivity
  have hH (j : Fin 6) : 0≤H j := by dsimp only [H]; positivity
  have h3 : V 3 2+H 3≤S := by dsimp only [S]; linarith [hV 0 0,hV 1 1,hV 2 1,hV 4 2,hV 5 2,hH 4,hH 5]
  have h4 : V 4 2+H 4≤S := by dsimp only [S]; linarith [hV 0 0,hV 1 1,hV 2 1,hV 3 2,hV 5 2,hH 3,hH 5]
  have h5 : V 5 2+H 5≤S := by dsimp only [S]; linarith [hV 0 0,hV 1 1,hV 2 1,hV 3 2,hV 4 2,hH 3,hH 4]
  have he (j : Fin 6) : R^2*sourceScaledHolderNorm R (Q j 2)=V j 2+H j := by
    rw [sourceScaledHolderNorm_eq]
    dsimp only [V,H]
    ring
  change R^2*sourceScaledHolderNorm R (Q (⟨i.val+3,by omega⟩ : Fin 6) 2)≤S
  rw [he]
  fin_cases i
  · exact h3
  · exact h4
  · exact h5

theorem filledPhysical_second_circle_trace_norm_le (d : ℝ) {k R : ℝ}
    (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)
    (E : FilledC2HolderJet (filledDoublingA d) α) (i : Fin 3) :
    R^2*‖holePhysicalCircleTraceCLM hR base Z hcircle hZ α
      (sourceRestriction Z (filledPhysicalCoordinateSource d hk base 2
        (E.val (⟨i.val+3,by omega⟩ : Fin 6))))‖≤
      2*filledPhysicalScaledPatchC2Norm d hk base R Z E := by
  let q := sourceRestriction Z (filledPhysicalCoordinateSource d hk base 2 (E.val (⟨i.val+3,by omega⟩ : Fin 6)))
  let T := holePhysicalCircleTraceCLM hR base Z hcircle hZ α q
  have hn : ‖T‖≤sourceScaledHolderNorm 1 T := by
    rw [norm_source_eq,sourceScaledHolderNorm_eq,Real.one_rpow,one_mul]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have ht := holePhysicalCircleTraceCLM_scaled_norm_le hR base Z hcircle hZ hα1 q
  calc
    _ ≤ R^2*(2*sourceScaledHolderNorm R q) :=
      mul_le_mul_of_nonneg_left (hn.trans ht) (sq_nonneg R)
    _ = 2*(R^2*sourceScaledHolderNorm R q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (filledPhysicalScaledPatchC2Norm_second_source_le d hk hR base Z E i) (by norm_num)

end Steklov.Realization.Analytic
