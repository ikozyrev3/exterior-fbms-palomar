module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledC2JetProduct
public import SteklovLean.Realization.Analytic.FilledCylinderMultipliers
public import SteklovLean.Realization.Analytic.Holder.SourceProductCLM

@[expose] public section

/-! Genuine localization identities for the universal filled-cylinder
Jacobi operator and Robin boundary value. These do not assert Schauder estimates. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4c15c688_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledJetJacobiCLM (a : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    FilledC2HolderJet a α →L[ℝ] FilledCylinderSource a α :=
  (filledC2CoordinateCLM a α 3+filledC2CoordinateCLM a α 5+
    (sourceProductCLM (filledCylinderPotentialSource a hα1)).comp (filledC2CoordinateCLM a α 0)).comp
      (filledC2JetSubmodule a α).subtypeL

def filledJetJacobiSource {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (U : FilledC2HolderJet a α) : FilledCylinderSource a α := filledJetJacobiCLM a hα1 U

theorem filledJetJacobiSource_values {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    values (filledJetJacobiSource hα1 U) p=values (U.val 3) p+values (U.val 5) p+
      2*neckPotential p.1.val*values (U.val 0) p := rfl


def filledJetJacobiCommutator {a : ℝ} {α : ℝ≥0} (U V : FilledC2HolderJet a α) : FilledCylinderSource a α :=
  sourceProduct (U.val 3+U.val 5) (V.val 0)+
    (2 : ℝ) • (sourceProduct (U.val 1) (V.val 1)+sourceProduct (U.val 2) (V.val 2))

theorem filledJetJacobi_product_identity {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (U V : FilledC2HolderJet a α) :
    filledJetJacobiSource hα1 (filledC2JetProduct U V)=
      sourceProduct (U.val 0) (filledJetJacobiSource hα1 V)+filledJetJacobiCommutator U V := by
  apply source_ext
  intro p
  rw [filledJetJacobiSource_values,filledSource_add_value,sourceProduct_values,filledJetJacobiSource_values]
  simp [filledC2JetProduct,filledC2ProductCoordinates,filledJetJacobiCommutator,
    filledSource_add_value,filledSource_smul_value]
  ring

theorem norm_filledJetJacobiCommutator_le_lower {a : ℝ} {α : ℝ≥0} (U V : FilledC2HolderJet a α) :
    ‖filledJetJacobiCommutator U V‖≤4*‖U‖*(‖V.val 0‖+‖V.val 1‖+‖V.val 2‖) := by
  have hj (i : Fin 6) : ‖U.val i‖≤‖U‖ := norm_le_pi_norm U.val i
  have h35 : ‖U.val 3+U.val 5‖≤2*‖U‖ :=
    (norm_add_le _ _).trans ((add_le_add (hj 3) (hj 5)).trans_eq (by ring))
  have hp : ‖sourceProduct (U.val 3+U.val 5) (V.val 0)‖≤4*‖U‖*‖V.val 0‖ :=
    (norm_sourceProduct_le _ _).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h35 (by norm_num : (0 : ℝ)≤2))
        (norm_nonneg _)).trans_eq (by ring))
  have hq (i : Fin 6) : ‖sourceProduct (U.val i) (V.val i)‖≤2*‖U‖*‖V.val i‖ :=
    (norm_sourceProduct_le _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hj i) (by norm_num : (0 : ℝ)≤2)) (norm_nonneg _))
  have hs : ‖(2 : ℝ) • (sourceProduct (U.val 1) (V.val 1)+sourceProduct (U.val 2) (V.val 2))‖≤
      4*‖U‖*(‖V.val 1‖+‖V.val 2‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hq 1) (hq 2)))
      (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hp hs).trans_eq (by ring))

def filledJetRobinValue {a : ℝ} {α : ℝ≥0} (c : ℝ) (U : FilledC2HolderJet a α)
    (θ : AddCircle (2*Real.pi)) : ℝ :=
  values (U.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
    c*values (U.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)


theorem filledJetRobin_product_identity {a : ℝ} {α : ℝ≥0} (c : ℝ)
    (U V : FilledC2HolderJet a α) (θ : AddCircle (2*Real.pi)) :
    filledJetRobinValue c (filledC2JetProduct U V) θ=
      values (U.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)*filledJetRobinValue c V θ+
      values (U.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)*
        values (V.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ) := by
  simp [filledJetRobinValue,filledC2JetProduct,filledC2ProductCoordinates,filledSource_add_value]
  ring


end Steklov.Realization.Analytic


