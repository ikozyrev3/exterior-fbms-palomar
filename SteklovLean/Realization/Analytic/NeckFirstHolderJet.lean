module

public import SteklovLean.Realization.Analytic.NeckC2HolderJet
public import SteklovLean.Realization.Analytic.NeckFirstProfileModeHolder
public import SteklovLean.Realization.Analytic.NeckSeparatedHolderCompatibility

@[expose] public section

/-! # The actual zero-gauge first-harmonic six-coordinate Holder jet -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_099f7223_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def firstEndHolderAmbient (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) : NeckC2HolderAmbient S α :=
  (firstEndRadialProfileSource χ hS hα1 a b sine 0,
   (firstEndRadialProfileSource χ hS hα1 a b sine 1,
   (correctionAngularSign sine • firstEndRadialProfileSource χ hS hα1 a b (!sine) 0,
   (firstEndRadialProfileSource χ hS hα1 a b sine 2,
   (correctionAngularSign sine • firstEndRadialProfileSource χ hS hα1 a b (!sine) 1,
    (-1 : ℝ) • firstEndRadialProfileSource χ hS hα1 a b sine 0)))))

theorem firstEndHolderAmbient_values (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) (p : AngularCylinder S) :
    let U := firstEndHolderAmbient χ hS hα1 a b sine
    values U.1 p = firstEndValueMap χ S a b p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2 ∧
    values U.2.1 p = firstEndRadialMap χ S a b p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2 ∧
    values U.2.2.1 p = correctionAngularSign sine*(firstEndValueMap χ S a b p.1.val*realAngularMode (2 * Real.pi) (!sine) 1 p.2) ∧
    values U.2.2.2.1 p = firstEndSecondMap χ S a b p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2 ∧
    values U.2.2.2.2.1 p = correctionAngularSign sine*(firstEndRadialMap χ S a b p.1.val*realAngularMode (2 * Real.pi) (!sine) 1 p.2) ∧
    values U.2.2.2.2.2 p = (-1 : ℝ)*(firstEndValueMap χ S a b p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem norm_firstEndHolderAmbient_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) :
    ‖firstEndHolderAmbient χ hS hα1 a b sine‖ ≤ 6*firstEndC3UniformConstant χ*(|a|+|b|) := by
  have hm (phase : Bool) (j : Fin 3) := norm_firstEndRadialProfileSource_le χ hS hα1 a b phase j
  have hs (c : ℝ) (hc : |c| = 1) (phase : Bool) (j : Fin 3) :
      ‖c • firstEndRadialProfileSource χ hS hα1 a b phase j‖ ≤ 6*firstEndC3UniformConstant χ*(|a|+|b|) := by
    rw [norm_smul,Real.norm_eq_abs,hc,one_mul]
    exact hm phase j
  change max ‖_‖ (max ‖_‖ (max ‖_‖ (max ‖_‖ (max ‖_‖ ‖_‖)))) ≤ _
  exact max_le (hm sine 0) (max_le (hm sine 1)
    (max_le (hs _ (abs_correctionAngularSign sine) (!sine) 0)
    (max_le (hm sine 2) (max_le (hs _ (abs_correctionAngularSign sine) (!sine) 1)
      (hs (-1) (by norm_num) sine 0)))))

theorem firstEndHolderAmbient_mem (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) :
    firstEndHolderAmbient χ hS hα1 a b sine ∈ neckC2JetSubmodule (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α := by
  let U := firstEndHolderAmbient χ hS hα1 a b sine
  have hv := firstEndHolderAmbient_values χ hS hα1 a b sine
  apply (mem_neckC2JetSubmodule_iff _ U).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply neckRadialCompatible_firstMode _ U.1 U.2.1 (firstEndValueMap χ S a b) (firstEndRadialMap χ S a b) 1 sine
      (hasDerivAt_firstEndSolution χ S a b)
    · intro p; simpa only [one_mul] using (hv p).1
    · intro p; simpa only [one_mul] using (hv p).2.1
  · apply neckRadialCompatible_firstMode _ U.2.1 U.2.2.2.1 (firstEndRadialMap χ S a b) (firstEndSecondMap χ S a b) 1 sine
      (hasDerivAt_firstEndSolutionDerivative χ S a b)
    · intro p; simpa only [one_mul] using (hv p).2.1
    · intro p; simpa only [one_mul] using (hv p).2.2.2.1
  · apply neckRadialCompatible_firstMode _ U.2.2.1 U.2.2.2.2.1
      (firstEndValueMap χ S a b) (firstEndRadialMap χ S a b) (correctionAngularSign sine) (!sine)
      (hasDerivAt_firstEndSolution χ S a b)
    · intro p; exact (hv p).2.2.1
    · intro p; exact (hv p).2.2.2.2.1
  · apply neckAngularCompatible_firstMode U.1 U.2.2.1 (firstEndValueMap χ S a b) 1 sine
    · intro p; simpa only [one_mul] using (hv p).1
    · intro p; simpa only [one_mul] using (hv p).2.2.1
  · apply neckAngularCompatible_firstMode U.2.1 U.2.2.2.2.1 (firstEndRadialMap χ S a b) 1 sine
    · intro p; simpa only [one_mul] using (hv p).2.1
    · intro p; simpa only [one_mul] using (hv p).2.2.2.2.1
  · apply neckAngularCompatible_firstMode U.2.2.1 U.2.2.2.2.2 (firstEndValueMap χ S a b) (correctionAngularSign sine) (!sine)
    · intro p; exact (hv p).2.2.1
    · intro p
      rw [(hv p).2.2.2.2.2]
      cases sine <;> simp only [correctionAngularSign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> ring

def firstEndCompatibleJet (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) :
    NeckC2HolderJet (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α :=
  ⟨firstEndHolderAmbient χ hS hα1 a b sine,firstEndHolderAmbient_mem χ hS hα1 a b sine⟩

theorem norm_firstEndCompatibleJet_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) :
    ‖firstEndCompatibleJet χ hS hα1 a b sine‖ ≤ 6*firstEndC3UniformConstant χ*(|a|+|b|) :=
  norm_firstEndHolderAmbient_le χ hS hα1 a b sine

end Steklov.Realization.Analytic.Neck
