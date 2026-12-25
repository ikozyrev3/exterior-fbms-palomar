module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherSum
public import SteklovLean.Realization.Analytic.FilledCylinderMeanSource
public import SteklovLean.Realization.Analytic.FilledFirstClassicalNorm

@[expose] public section

/-! Actual zero/first Green modes of the genuine full half-cylinder source,
with classical scalar norms controlled by that original source norm. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Set Holder Neck

def filledCylinderZeroMode {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) : ℝ → ℝ :=
  filledZeroCandidate c d a (filledCylinderPhysicalMeanSource hα δ f)

def filledCylinderEndConstant {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) : ℝ :=
  filledZeroEndConstant c d a (filledCylinderPhysicalMeanSource hα δ f)

def filledCylinderFirstMode {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c δ : ℝ) (f : FilledCylinderSource a α) (sine : Bool) : ℝ → ℝ :=
  filledFirstPotential c a (filledCylinderModeSource hα δ f sine 1)


theorem exists_filledCylinderFirst_classical_norm_data {a c δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (ha : 0≤a)
    (hw : zeroField a=c) (hδ : 0≤δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (sine : Bool) :
    ∃ f0 f1 f2 : Ici a →ᵇ ℝ,
      (∀ t, f0 t=filledFirstWeightedValue c δ a (filledCylinderModeSource hα δ f sine 1) t.val) ∧
      (∀ t, f1 t=filledFirstWeightedJetFirst c δ a (filledCylinderModeSource hα δ f sine 1) t.val) ∧
      (∀ t, f2 t=filledFirstWeightedJetSecond c δ a (filledCylinderModeSource hα δ f sine 1) t.val) ∧
      MemHolder α f2 ∧
      ‖f0‖+‖f1‖+‖f2‖+(nnHolderNorm α f2 : ℝ)≤(90+220*filledFirstSizeConstant δ)*‖f‖ := by
  obtain ⟨f0,f1,f2,hv0,hv1,hv2,hh,hn⟩ := exists_filledFirst_halfLine_source_norm_data
    hc ha hw hδ hδ1 hα hα1 (filledCylinderCoefficientSource hα f sine 1)
  refine ⟨f0,f1,f2,hv0,hv1,hv2,hh,?_⟩
  have hv : ‖values (filledCylinderCoefficientSource hα f sine 1)‖≤2*‖f‖ :=
    (norm_fst_le (filledCylinderCoefficientSource hα f sine 1).val).trans
      (norm_filledCylinderCoefficientSource_le hα f sine 1)
  have hq : ‖quotient (filledCylinderCoefficientSource hα f sine 1)‖≤2*‖f‖ :=
    (norm_snd_le (filledCylinderCoefficientSource hα f sine 1).val).trans
      (norm_filledCylinderCoefficientSource_le hα f sine 1)
  have hC : 0≤44+110*filledFirstSizeConstant δ := by positivity [filledFirstSizeConstant_nonneg hδ1]
  have hm := mul_le_mul_of_nonneg_left hv hC
  nlinarith only [hn,hq,hm]

def filledCylinderCandidate {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (p : FilledCylinder a) : ℝ :=
  filledCylinderZeroMode hα c d δ f p.1.val+
    filledCylinderFirstMode hα c δ f false p.1.val*circleCosine (2*Real.pi) 1 p.2+
    filledCylinderFirstMode hα c δ f true p.1.val*circleSine (2*Real.pi) 1 p.2+
    Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p

theorem filledCylinderCandidate_weighted_residual {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    Real.exp (δ*p.1.val)*(filledCylinderCandidate hα c d δ f p-filledCylinderEndConstant hα c d δ f)=
      filledZeroWeightedResidual c d δ a (filledCylinderPhysicalMeanSource hα δ f) p.1.val+
      filledFirstWeightedValue c δ a (filledCylinderModeSource hα δ f false 1) p.1.val*circleCosine (2*Real.pi) 1 p.2+
      filledFirstWeightedValue c δ a (filledCylinderModeSource hα δ f true 1) p.1.val*circleSine (2*Real.pi) 1 p.2+
      filledCylinderHigherWeightedSum hα c d δ f p := by
  have he : Real.exp (δ*p.1.val)*Real.exp (-δ*p.1.val)=1 := by
    rw [← Real.exp_add,show δ*p.1.val+(-δ*p.1.val)=0 by ring,Real.exp_zero]
  have h := congrArg (fun z : ℝ => z*filledCylinderHigherWeightedSum hα c d δ f p) he
  unfold filledCylinderCandidate filledCylinderZeroMode filledCylinderEndConstant filledCylinderFirstMode
    filledZeroWeightedResidual filledFirstWeightedValue
  nlinarith only [h]

end Steklov.Realization.Analytic
