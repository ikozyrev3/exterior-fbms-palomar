module

public import SteklovLean.Realization.Analytic.NeckHigherClosedFirstHolder

@[expose] public section

/-! The original higher solution as a genuinely compatible closed-cylinder C2,alpha jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def higherClosedC2Ambient {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : NeckC2HolderAmbient S α :=
  (higherAngularHeightSource hS hα0 hα1.le q,
    higherClosedRadialFirstSource hS hα0 hα1 q,
    higherClosedAngularFirstSource hS hα0 hα1 q,
    higherClosedRadialHessianSource hS hα0 hα1 q,
    higherClosedMixedHessianSource hS hα0 hα1 q,
    higherClosedAngularHessianSource hS hα0 hα1 q)

theorem higherClosedC2Ambient_mem {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    higherClosedC2Ambient hS hα0 hα1 q ∈ neckC2JetSubmodule (show 0 ≤ S by linarith) α := by
  apply (mem_neckC2JetSubmodule_iff (show 0 ≤ S by linarith) _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (mem_neckRadialCompatibleSubmodule_iff (show 0 ≤ S by linarith) _).mpr
    intro θ s t
    exact higherHeight_closed_radial_integral hS hα0 q θ s t
  · apply (mem_neckRadialCompatibleSubmodule_iff (show 0 ≤ S by linarith) _).mpr
    intro θ s t
    exact higherRadialFirst_closed_radial_integral hS hα0 hα1 q θ s t
  · apply (mem_neckRadialCompatibleSubmodule_iff (show 0 ≤ S by linarith) _).mpr
    intro θ s t
    exact higherAngularFirst_closed_radial_integral hS hα0 hα1 q θ s t
  · apply (mem_neckAngularCompatibleSubmodule_iff S _).mpr
    intro r θ
    exact higherHeight_closed_angular_integral hS hα0 q r θ
  · apply (mem_neckAngularCompatibleSubmodule_iff S _).mpr
    intro r θ
    exact higherRadialFirst_closed_angular_integral hS hα0 hα1 q r θ
  · apply (mem_neckAngularCompatibleSubmodule_iff S _).mpr
    intro r θ
    exact higherAngularFirst_closed_angular_integral hS hα0 hα1 q r θ

/-- All six coordinates are the original height and its actual derivatives; compatibility
is proved from the six integral identities, rather than supplied as a hypothesis. -/
def higherClosedC2HolderJet {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    NeckC2HolderJet (show 0 ≤ S by linarith) α :=
  ⟨higherClosedC2Ambient hS hα0 hα1 q,higherClosedC2Ambient_mem hS hα0 hα1 q⟩


def higherRRHolderConstant (α : ℝ≥0) : ℝ :=
  (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
    4*poissonJointHolderConstant α*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
    (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))

def higherAAHolderConstant (α : ℝ≥0) : ℝ :=
  (1+max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
    4*poissonJointHolderConstant α*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
    (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))

def higherClosedC2HolderConstant (α : ℝ≥0) : ℝ :=
  max (max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))
    (max (max (2*higherAngularRadialC1Constant α) (higherRRHolderConstant α+higherMixedJointHolderConstant α))
      (max (max (2*higherAngularRadialC1Constant α) (higherMixedJointHolderConstant α+higherAAHolderConstant α))
        (max (higherRRHolderConstant α) (max (higherMixedJointHolderConstant α) (higherAAHolderConstant α)))))

/-- Closed-cylinder same-exponent Schauder bound for the original higher solution,
uniform in every neck length `S >= 1`. -/
theorem norm_higherClosedC2HolderJet_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedC2HolderJet hS hα0 hα1 q‖ ≤ higherClosedC2HolderConstant α*‖q‖ := by
  have hrr : ‖higherClosedRadialHessianSource hS hα0 hα1 q‖ ≤ higherRRHolderConstant α*‖q‖ :=
    norm_higherClosedRadialHessianSource_le hS hα0 hα1 q
  have haa : ‖higherClosedAngularHessianSource hS hα0 hα1 q‖ ≤ higherAAHolderConstant α*‖q‖ :=
    norm_higherClosedAngularHessianSource_le hS hα0 hα1 q
  have hm := norm_higherClosedMixedHessianSource_uniform_le hS hα0 hα1 q
  have hr : ‖higherClosedRadialFirstSource hS hα0 hα1 q‖ ≤
      max (2*higherAngularRadialC1Constant α) (higherRRHolderConstant α+higherMixedJointHolderConstant α)*‖q‖ := by
    apply (norm_higherClosedRadialFirstSource_le hS hα0 hα1 q).trans
    rw [max_mul_of_nonneg _ _ (norm_nonneg q),add_mul]
    exact max_le_max le_rfl (add_le_add hrr hm)
  have ha : ‖higherClosedAngularFirstSource hS hα0 hα1 q‖ ≤
      max (2*higherAngularRadialC1Constant α) (higherMixedJointHolderConstant α+higherAAHolderConstant α)*‖q‖ := by
    apply (norm_higherClosedAngularFirstSource_le hS hα0 hα1 q).trans
    rw [max_mul_of_nonneg _ _ (norm_nonneg q),add_mul]
    exact max_le_max le_rfl (add_le_add hm haa)
  change ‖higherClosedC2Ambient hS hα0 hα1 q‖ ≤ _
  simp only [higherClosedC2Ambient,Prod.norm_def]
  have hb := max_le_max (norm_higherAngularHeightSource_le hS hα0 hα1.le q)
    (max_le_max hr (max_le_max ha (max_le_max hrr (max_le_max hm haa))))
  simpa only [higherClosedC2HolderConstant, max_mul_of_nonneg _ _ (norm_nonneg q)] using hb

end Steklov.Realization.Analytic.Neck
