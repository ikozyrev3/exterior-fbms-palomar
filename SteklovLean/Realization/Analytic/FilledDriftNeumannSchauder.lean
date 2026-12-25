module

public import SteklovLean.Realization.Analytic.FilledFlatNeumannSchauder

@[expose] public section

/-! Uniform global Neumann estimate for the actual drifted Jacobi operator,
proved by the flat estimate and lower-order absorption. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledEvenReflectedSource_restriction_identity {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) :
    filledDoubledSourceRestriction a (filledEvenReflectedSource f)=f := by
  apply source_ext
  intro p
  change values f (filledCylinderFold a (p.1.val,p.2))=values f p
  rw [filledCylinderFold_on_closed_end]

theorem norm_filledEvenReflectedSource_eq {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) : ‖filledEvenReflectedSource f‖=‖f‖ := by
  apply le_antisymm (norm_filledEvenReflectedSource_le f)
  calc
    ‖f‖ = ‖filledDoubledSourceRestriction a (filledEvenReflectedSource f)‖ :=
      congrArg norm (filledEvenReflectedSource_restriction_identity f).symm
    _ ≤ ‖filledEvenReflectedSource f‖ := norm_filledDoubledSourceRestriction_le a _

theorem norm_filled_flat_laplacian_le_drift {a : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (c : ℝ) (U : FilledC2HolderJet a α) :
    ‖U.val 3+U.val 5‖ ≤ ‖filledNeumannDriftJacobiSource hα1 c U‖+
      ‖filledReflectedDriftLowerSource hα1 c U‖ := by
  have he := eq_sub_of_add_eq (filledReflectedNeumannDrift_equation hα1 c U)
  have hn : ‖filledReflectedFlatLaplacianSource U‖=‖U.val 3+U.val 5‖ := norm_filledEvenReflectedSource_eq _
  rw [← hn,he]
  exact (norm_sub_le _ _).trans (add_le_add (norm_filledEvenReflectedSource_le _) le_rfl)

theorem filledDriftNeumann_schauder_norm_bound {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a c A : ℝ}, 0 ≤ c → c ≤ 1 → ∀ U : FilledC2HolderJet a α,
      (∀ θ, filledJetRobinValue 0 U θ=0) → 0 ≤ A → (∀ p, |values (U.val 0) p| ≤ A) →
      ‖U‖ ≤ C*(‖filledNeumannDriftJacobiSource hα1.le c U‖+A) := by
  let F : ℝ := 2+4*wholeCylinderMeanZeroValueConstant α
  have hF : 0 < F := by
    have hK := (wholeCylinderMeanZeroValueConstant_bounds α).1
    dsimp [F]
    positivity
  let ε : ℝ := 1/(2*F)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hFe : F*ε=1/2 := by dsimp [ε]; field_simp
  obtain ⟨D,hD,habs⟩ := filledReflectedDriftLowerSource_absorption hα1 hε
  let C : ℝ := 2*F+2*F*D+8
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a c A hc hc1 U hB hA hv
  have hflat := filledFlatNeumann_schauder_norm_bound hα hα1 U hB hA hv
  change ‖U‖ ≤ F*‖U.val 3+U.val 5‖+4*A at hflat
  have hlow := habs hc hc1 U hA hv
  have hdelta := norm_filled_flat_laplacian_le_drift hα1.le c U
  have hweighted := mul_le_mul_of_nonneg_left hdelta hF.le
  have habsWeighted := mul_le_mul_of_nonneg_left hlow hF.le
  have hcancel := congrArg (fun x : ℝ => x*‖U‖) hFe
  have hfinal : ‖U‖ ≤ (2*F)*‖filledNeumannDriftJacobiSource hα1.le c U‖+(2*F*D+8)*A := by
    nlinarith only [hflat,hweighted,habsWeighted,hcancel]
  have hC0 : 2*F ≤ C := by dsimp [C]; nlinarith only [mul_pos hF hD]
  have hC1 : 2*F*D+8 ≤ C := by dsimp [C]; linarith only [hF]
  calc
    ‖U‖ ≤ (2*F)*‖filledNeumannDriftJacobiSource hα1.le c U‖+(2*F*D+8)*A := hfinal
    _ ≤ C*‖filledNeumannDriftJacobiSource hα1.le c U‖+C*A := add_le_add
      (mul_le_mul_of_nonneg_right hC0 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hC1 hA)
    _ = _ := by ring

end Steklov.Realization.Analytic
