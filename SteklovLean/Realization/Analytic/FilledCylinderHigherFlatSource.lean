module

public import SteklovLean.Realization.Analytic.FilledCylinderGlobalExtension
public import SteklovLean.Realization.Analytic.FilledCylinderHigherHolder
public import SteklovLean.Realization.Analytic.FilledCylinderMultipliers
public import SteklovLean.Realization.Analytic.FilledCylinderSourceSplit
public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! Actual same-exponent Holder source for the flat equation of the higher
filled field, with uniform norm and a norm-controlled whole-cylinder extension.
No classical Hessian or second-derivative convergence is assumed here. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck

def filledCylinderHigherUnweightedSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  sourceProduct (filledCylinderDecayWeightSource hα1 ha hδ hδ1)
    (filledCylinderHigherWeightedSource hα hα1 hc hd hδ hδ1 f)


theorem norm_filledCylinderHigherUnweightedSource_le {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherUnweightedSource hα hα1 hc hd ha hδ hδ1 f‖≤
      4*filledCylinderHigherHolderConstant α*‖f‖ := by
  have h0 := norm_filledCylinderDecayWeightSource_le hα1 ha hδ hδ1
  have h1 := norm_filledCylinderHigherWeightedSource_le hα hα1 hc hd hδ hδ1 f
  apply (norm_sourceProduct_le _ _).trans
  have h := mul_le_mul (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ)≤2)) h1
    (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*2)
  exact h.trans_eq (by ring)

def filledCylinderHigherFlatSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  sourceProduct (filledCylinderDecayWeightSource hα1 ha hδ hδ1) (filledCylinderHighSource hα hα1 f)-
    sourceProduct (filledCylinderPotentialSource a hα1)
      (filledCylinderHigherUnweightedSource hα hα1 hc hd ha hδ hδ1 f)

theorem filledCylinderHigherFlatSource_values {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f) p=
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) p.1.val p.2-
        2*neckPotential p.1.val*(Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p) := by
  have hp : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  change Real.exp (-δ*p.1.val)*values (filledCylinderHighSource hα hα1 f) p-_= _
  unfold filledCylinderPhysicalSource
  rw [hp]
  rfl

theorem norm_filledCylinderHigherFlatSource_le {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (56+32*filledCylinderHigherHolderConstant α)*‖f‖ := by
  have h0 := norm_filledCylinderDecayWeightSource_le hα1 ha hδ hδ1
  have h1 := norm_filledCylinderHighSource_le hα hα1 f
  have h2 := norm_filledCylinderPotentialSource_le a hα1
  have h3 := norm_filledCylinderHigherUnweightedSource_le hα hα1 hc hd ha hδ hδ1 f
  have hL := (norm_sourceProduct_le (filledCylinderDecayWeightSource hα1 ha hδ hδ1)
    (filledCylinderHighSource hα hα1 f)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ)≤2)) h1
      (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*2))
  have hR := (norm_sourceProduct_le (filledCylinderPotentialSource a hα1)
    (filledCylinderHigherUnweightedSource hα hα1 hc hd ha hδ hδ1 f)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ)≤2)) h3
      (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*4))
  exact (norm_sub_le _ _).trans (by nlinarith only [hL,hR])

def filledCylinderHigherFlatGlobalSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : Source GlobalAngularCylinder α :=
  filledCylinderGlobalExtensionCLM a α (filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f)

theorem filledCylinderHigherFlatGlobalSource_on_end {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) (p.1.val,p.2)=
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) p.1.val p.2-
        2*neckPotential p.1.val*(Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p) := by
  rw [filledCylinderHigherFlatGlobalSource,filledCylinderGlobalExtensionCLM_on_end,
    filledCylinderHigherFlatSource_values]

theorem norm_filledCylinderHigherFlatGlobalSource_le {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (56+32*filledCylinderHigherHolderConstant α)*‖f‖ :=
  (norm_filledCylinderGlobalExtensionCLM_apply_le _).trans
    (norm_filledCylinderHigherFlatSource_le hα hα1 hc hd ha hδ hδ1 f)

end Steklov.Realization.Analytic
