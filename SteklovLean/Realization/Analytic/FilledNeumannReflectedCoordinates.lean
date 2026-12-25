module

public import SteklovLean.Realization.Analytic.FilledNeumannReflection
public import SteklovLean.Realization.Analytic.FilledReflectedSources

@[expose] public section

/-! A bounded genuine extension of all six Neumann jet coordinates into
Holder Sources on the doubled cylinder. Differential compatibility across
the seam is a separate obligation, not a field assumed in this construction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledNeumann_boundary_radial_zero {a : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)
    (θ : AddCircle (2*Real.pi)) :
    values (U.val 1) ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0 := by
  simpa only [filledJetRobinValue,zero_mul,sub_zero] using hB θ

def filledNeumannReflectedCoordinates {a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) :
    Fin 6 → Source FilledDoubledCylinder α :=
  ![filledEvenReflectedSource (U.val 0),
    filledOddReflectedSource hα (U.val 1) (filledNeumann_boundary_radial_zero U hB),
    filledEvenReflectedSource (U.val 2),filledEvenReflectedSource (U.val 3),
    filledOddReflectedSource hα (U.val 4) (filledNeumann_boundary_mixed_zero U hB),
    filledEvenReflectedSource (U.val 5)]

theorem norm_filledNeumannReflectedCoordinates_le {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) :
    ‖filledNeumannReflectedCoordinates hα U hB‖ ≤ 2*‖U‖ := by
  have he (i : Fin 6) : ‖filledEvenReflectedSource (U.val i)‖ ≤ 2*‖U‖ :=
    (norm_filledEvenReflectedSource_le _).trans
      ((norm_filledC2HolderJet_coordinate_le U i).trans (by nlinarith [norm_nonneg U]))
  have ho (i : Fin 6) (hz : ∀ θ, values (U.val i) ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0) :
      ‖filledOddReflectedSource hα (U.val i) hz‖ ≤ 2*‖U‖ :=
    (norm_filledOddReflectedSource_le hα _ hz).trans
      (mul_le_mul_of_nonneg_left (norm_filledC2HolderJet_coordinate_le U i) (by norm_num))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact he 0
  · exact ho 1 (filledNeumann_boundary_radial_zero U hB)
  · exact he 2
  · exact he 3
  · exact ho 4 (filledNeumann_boundary_mixed_zero U hB)
  · exact he 5

theorem filledCylinderFold_on_closed_end {a : ℝ} (t : Ici a) (θ : AddCircle (2*Real.pi)) :
    filledCylinderFold a (t.val,θ) = (t,θ) := by
  apply Prod.ext
  · apply Subtype.ext
    change a+|t.val-a| = t.val
    rw [abs_of_nonneg (sub_nonneg.mpr t.property)]
    ring
  · rfl

theorem filledNeumannReflectedCoordinates_restrict {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)
    (i : Fin 6) (t : Ici a) (θ : AddCircle (2*Real.pi)) :
    values (filledNeumannReflectedCoordinates hα U hB i) (t.val,θ) = values (U.val i) (t,θ) := by
  fin_cases i <;> simp [filledNeumannReflectedCoordinates,filledOddReflectedSource_values,
    filledOddReflectedValue,(show a ≤ t.val from t.property),filledCylinderFold_on_closed_end]

def filledClosedEndInclusion (a : ℝ) : C(FilledCylinder a,FilledDoubledCylinder) :=
  ⟨fun p => (p.1.val,p.2), by fun_prop⟩

theorem filledClosedEndInclusion_isometry (a : ℝ) : Isometry (filledClosedEndInclusion a) :=
  Isometry.of_dist_eq (fun _ _ => rfl)

def filledDoubledSourceRestriction (a : ℝ) {α : ℝ≥0} (f : Source FilledDoubledCylinder α) :
    FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledClosedEndInclusion a) (filledClosedEndInclusion_isometry a).lipschitzWith f

theorem norm_filledDoubledSourceRestriction_le (a : ℝ) {α : ℝ≥0} (f : Source FilledDoubledCylinder α) :
    ‖filledDoubledSourceRestriction a f‖ ≤ ‖f‖ := norm_nonexpandingSourcePullback_le _ _ f

theorem filledNeumannReflectedCoordinates_restriction_identity {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)
    (i : Fin 6) :
    filledDoubledSourceRestriction a (filledNeumannReflectedCoordinates hα U hB i) = U.val i := by
  apply source_ext
  intro p
  exact filledNeumannReflectedCoordinates_restrict hα U hB i p.1 p.2

theorem norm_filledNeumannReflectedCoordinates_lower {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) :
    ‖U‖ ≤ ‖filledNeumannReflectedCoordinates hα U hB‖ := by
  apply norm_filledC2HolderJet_le _ (norm_nonneg _)
  intro i
  rw [← filledNeumannReflectedCoordinates_restriction_identity hα U hB i]
  exact (norm_filledDoubledSourceRestriction_le _ _).trans
    (norm_le_pi_norm (filledNeumannReflectedCoordinates hα U hB) i)

end Steklov.Realization.Analytic
