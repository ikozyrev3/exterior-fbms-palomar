module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetExt
public import SteklovLean.Realization.Analytic.NeckRadialJetLift

@[expose] public section

/-! Constant-in-angle compatible cylinder lifting with uniform operator bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_8b9b55cd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckRadialJetAmbient {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f : IntervalJet (show -S ≤ S by linarith) α) : NeckC2HolderAmbient S α :=
  (neckRadialSource (intervalJetLowerSource hα1 f false),
    (neckRadialSource (intervalJetLowerSource hα1 f true),
      (0,(neckRadialSource f.val.2.2,(0,0)))))

theorem neckRadialSource_pair_compatible {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (Icc (-S) S) α)
    (h : ∀ x y : Icc (-S) S, values u y - values u x =
      intervalIntegralCLM (show -S ≤ S by linarith) x.val y.val (values v)) :
    (neckRadialSource u,neckRadialSource v) ∈ neckRadialCompatibleSubmodule hS α := by
  apply (mem_neckRadialCompatibleSubmodule_iff hS _).mpr
  intro θ x y
  have he : neckSourceHeightSliceCLM S α θ (neckRadialSource v) = values v := by ext t; rfl
  change values u y - values u x = _
  rw [he]
  exact h x y

theorem neckRadialSource_angular_compatible {S : ℝ} {α : ℝ≥0}
    (u : Source (Icc (-S) S) α) :
    (neckRadialSource u,0) ∈ neckAngularCompatibleSubmodule S α := by
  apply neckAngularCompatible_of_hasDerivAt
  intro t θ
  exact hasDerivAt_const θ (values u t)

theorem neckRadialJetAmbient_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α) :
    neckRadialJetAmbient hS hα1 f ∈ neckC2JetSubmodule hS α := by
  apply (mem_neckC2JetSubmodule_iff _ _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply neckRadialSource_pair_compatible hS
    intro x y
    have he : values (intervalJetLowerSource hα1 f true) = f.val.2.1 := by
      ext t; rfl
    change f.val.1 y - f.val.1 x = _
    rw [he]
    exact (f.property x y).1
  · apply neckRadialSource_pair_compatible hS
    intro x y
    exact (f.property x y).2
  · exact (neckRadialCompatibleSubmodule hS α).zero_mem
  · exact neckRadialSource_angular_compatible _
  · exact neckRadialSource_angular_compatible _
  · exact (neckAngularCompatibleSubmodule S α).zero_mem

def neckRadialCompatibleJet {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (f : IntervalJet (show -S ≤ S by linarith) α) : NeckC2HolderJet hS α :=
  ⟨neckRadialJetAmbient hS hα1 f,neckRadialJetAmbient_mem hS hα1 f⟩

@[simp] theorem neckRadialCompatibleJet_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α) (p : AngularCylinder S) :
    values (neckRadialCompatibleJet hS hα1 f).val.1 p = f.val.1 p.1 := rfl

theorem norm_neckRadialCompatibleJet_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α) :
    ‖neckRadialCompatibleJet hS hα1 f‖ ≤ 2 * ‖f‖ := by
  have h0 := (norm_neckRadialSource_le (intervalJetLowerSource hα1 f false)).trans
    (norm_intervalJetLowerSource_le hα1 f false)
  have h1 := (norm_neckRadialSource_le (intervalJetLowerSource hα1 f true)).trans
    (norm_intervalJetLowerSource_le hα1 f true)
  have h2 : ‖neckRadialSource f.val.2.2‖ ≤ 2 * ‖f‖ := by
    apply (norm_neckRadialSource_le f.val.2.2).trans
    have h := (norm_snd_le f.val.2).trans (norm_snd_le f.val)
    change ‖f.val.2.2‖ ≤ ‖f‖ at h
    linarith [norm_nonneg f]
  change max _ (max _ (max ‖(0 : Source (AngularCylinder S) α)‖
    (max _ (max ‖(0 : Source (AngularCylinder S) α)‖ ‖(0 : Source (AngularCylinder S) α)‖)))) ≤ _
  simp only [norm_zero]
  exact max_le h0 (max_le h1 (max_le (by positivity) (max_le h2 (max_le (by positivity) (by positivity)))))

def neckRadialCompatibleLinear {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    IntervalJet (show -S ≤ S by linarith) α →ₗ[ℝ] NeckC2HolderJet hS.le α where
  toFun := neckRadialCompatibleJet hS.le hα1
  map_add' f g := by
    apply neckC2HolderJet_ext_value hS
    intro p
    rfl
  map_smul' c f := by
    apply neckC2HolderJet_ext_value hS
    intro p
    rfl

def neckRadialCompatibleCLM {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    IntervalJet (show -S ≤ S by linarith) α →L[ℝ] NeckC2HolderJet hS.le α :=
  (neckRadialCompatibleLinear hS hα1).mkContinuous 2 (norm_neckRadialCompatibleJet_le hS.le hα1)


end Steklov.Realization.Analytic.Neck
