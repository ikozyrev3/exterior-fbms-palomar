module

public import SteklovLean.Realization.Analytic.FilledCylinderGlobalExtension
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveHolder
public import SteklovLean.Realization.Analytic.FilledCylinderMultipliers
public import SteklovLean.Realization.Analytic.FilledCylinderSourceSplit
public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! Actual flat source and comparison for every positive c.
The original Green field is retained throughout the construction. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_61355afd_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderHigherUnweightedSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  sourceProduct (filledCylinderDecayWeightSource hα1 ha hδ hδ1)
    (filledCylinderHigherWeightedSource_positive hα hα1 hc hcritical hδ hδ1 f)


theorem norm_filledCylinderHigherUnweightedSource_le_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherUnweightedSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      4*filledCylinderHigherHolderConstant α*‖f‖ := by
  have h0 := norm_filledCylinderDecayWeightSource_le hα1 ha hδ hδ1
  have h1 := norm_filledCylinderHigherWeightedSource_le_positive hα hα1 hc hcritical hδ hδ1 f
  apply (norm_sourceProduct_le _ _).trans
  have h := mul_le_mul (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ)≤2)) h1
    (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*2)
  exact h.trans_eq (by ring)

def filledCylinderHigherFlatSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  sourceProduct (filledCylinderDecayWeightSource hα1 ha hδ hδ1) (filledCylinderHighSource hα hα1 f)-
    sourceProduct (filledCylinderPotentialSource a hα1)
      (filledCylinderHigherUnweightedSource_positive hα hα1 hc hcritical ha hδ hδ1 f)

theorem filledCylinderHigherFlatSource_values_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderHigherFlatSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) p.1.val p.2-
        2*neckPotential p.1.val*(Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p) := by
  have hp : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  change Real.exp (-δ*p.1.val)*values (filledCylinderHighSource hα hα1 f) p-_= _
  unfold filledCylinderPhysicalSource
  rw [hp]
  rfl

theorem norm_filledCylinderHigherFlatSource_le_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherFlatSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      (56+32*filledCylinderHigherHolderConstant α)*‖f‖ := by
  have h0 := norm_filledCylinderDecayWeightSource_le hα1 ha hδ hδ1
  have h1 := norm_filledCylinderHighSource_le hα hα1 f
  have h2 := norm_filledCylinderPotentialSource_le a hα1
  have h3 := norm_filledCylinderHigherUnweightedSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f
  have hL := (norm_sourceProduct_le (filledCylinderDecayWeightSource hα1 ha hδ hδ1)
    (filledCylinderHighSource hα hα1 f)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ)≤2)) h1
      (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*2))
  have hR := (norm_sourceProduct_le (filledCylinderPotentialSource a hα1)
    (filledCylinderHigherUnweightedSource_positive hα hα1 hc hcritical ha hδ hδ1 f)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ)≤2)) h3
      (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*4))
  exact (norm_sub_le _ _).trans (by nlinarith only [hL,hR])

def filledCylinderHigherFlatGlobalSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : Source GlobalAngularCylinder α :=
  filledCylinderGlobalExtensionCLM a α (filledCylinderHigherFlatSource_positive hα hα1 hc hcritical ha hδ hδ1 f)

theorem filledCylinderHigherFlatGlobalSource_on_end_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) (p.1.val,p.2)=
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) p.1.val p.2-
        2*neckPotential p.1.val*(Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p) := by
  rw [filledCylinderHigherFlatGlobalSource_positive,filledCylinderGlobalExtensionCLM_on_end,
    filledCylinderHigherFlatSource_values_positive]

theorem norm_filledCylinderHigherFlatGlobalSource_le_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      (56+32*filledCylinderHigherHolderConstant α)*‖f‖ :=
  (norm_filledCylinderGlobalExtensionCLM_apply_le _).trans
    (norm_filledCylinderHigherFlatSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f)


end Steklov.Realization.Analytic
