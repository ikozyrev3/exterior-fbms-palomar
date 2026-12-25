module

public import SteklovLean.Realization.Analytic.NeckHolderPairCompatibility
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJet

@[expose] public section

/-! # A complete compatible C²,α coordinate carrier on the actual closed neck cylinder -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_0b9cfdc4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckC2CoordinateLinear (S : ℝ) (α : ℝ≥0) (j : Fin 6) :
    NeckC2HolderAmbient S α →ₗ[ℝ] Source (AngularCylinder S) α where
  toFun U := ![U.1,U.2.1,U.2.2.1,U.2.2.2.1,U.2.2.2.2.1,U.2.2.2.2.2] j
  map_add' := by intro U V; fin_cases j <;> rfl
  map_smul' := by intro c U; fin_cases j <;> rfl

theorem norm_neckC2CoordinateLinear_le (S : ℝ) (α : ℝ≥0) (j : Fin 6) (U : NeckC2HolderAmbient S α) :
    ‖neckC2CoordinateLinear S α j U‖ ≤ ‖U‖ := by
  fin_cases j
  · exact norm_fst_le U
  · exact (norm_fst_le U.2).trans (norm_snd_le U)
  · exact (norm_fst_le U.2.2).trans ((norm_snd_le U.2).trans (norm_snd_le U))
  · exact (norm_fst_le U.2.2.2).trans ((norm_snd_le U.2.2).trans ((norm_snd_le U.2).trans (norm_snd_le U)))
  · exact (norm_fst_le U.2.2.2.2).trans ((norm_snd_le U.2.2.2).trans ((norm_snd_le U.2.2).trans ((norm_snd_le U.2).trans (norm_snd_le U))))
  · exact (norm_snd_le U.2.2.2.2).trans ((norm_snd_le U.2.2.2).trans ((norm_snd_le U.2.2).trans ((norm_snd_le U.2).trans (norm_snd_le U))))

def neckC2CoordinateCLM (S : ℝ) (α : ℝ≥0) (j : Fin 6) :
    NeckC2HolderAmbient S α →L[ℝ] Source (AngularCylinder S) α :=
  (neckC2CoordinateLinear S α j).mkContinuous 1 (by
    intro U
    simpa only [one_mul] using norm_neckC2CoordinateLinear_le S α j U)

/-- First three edges are radial; last three are angular. -/
def neckC2EdgeIndices (i : Fin 6) : Fin 6 × Fin 6 :=
  ![(0,1),(1,3),(2,4),(0,2),(1,4),(2,5)] i

def neckC2EdgeCLM (S : ℝ) (α : ℝ≥0) (i : Fin 6) :
    NeckC2HolderAmbient S α →L[ℝ] NeckHolderPair S α :=
  (neckC2CoordinateCLM S α (neckC2EdgeIndices i).1).prod
    (neckC2CoordinateCLM S α (neckC2EdgeIndices i).2)

/-- Integral identities, rather than derivative conclusions as fields,
define this closed compatible submodule. -/
def neckC2JetSubmodule {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) : Submodule ℝ (NeckC2HolderAmbient S α) :=
  ⨅ i : Fin 6, (if i.val < 3 then neckRadialCompatibleSubmodule hS α else
    neckAngularCompatibleSubmodule S α).comap (neckC2EdgeCLM S α i).toLinearMap

theorem isClosed_neckC2JetSubmodule {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    IsClosed (neckC2JetSubmodule hS α : Set (NeckC2HolderAmbient S α)) := by
  simp only [neckC2JetSubmodule, Submodule.coe_iInf]
  apply isClosed_iInter
  intro i
  by_cases hi : i.val < 3
  · simp only [hi, ite_true]
    exact (isClosed_neckRadialCompatibleSubmodule hS α).preimage (neckC2EdgeCLM S α i).continuous
  · simp only [hi, ite_false]
    exact (isClosed_neckAngularCompatibleSubmodule S α).preimage (neckC2EdgeCLM S α i).continuous

theorem mem_neckC2JetSubmodule_iff {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderAmbient S α) :
    U ∈ neckC2JetSubmodule hS α ↔
    (U.1,U.2.1) ∈ neckRadialCompatibleSubmodule hS α ∧
    (U.2.1,U.2.2.2.1) ∈ neckRadialCompatibleSubmodule hS α ∧
    (U.2.2.1,U.2.2.2.2.1) ∈ neckRadialCompatibleSubmodule hS α ∧
    (U.1,U.2.2.1) ∈ neckAngularCompatibleSubmodule S α ∧
    (U.2.1,U.2.2.2.2.1) ∈ neckAngularCompatibleSubmodule S α ∧
    (U.2.2.1,U.2.2.2.2.2) ∈ neckAngularCompatibleSubmodule S α := by
  simp only [neckC2JetSubmodule, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

abbrev NeckC2HolderJet {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) := neckC2JetSubmodule hS α

instance neckC2HolderJetNormedAddCommGroup {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    NormedAddCommGroup (NeckC2HolderJet hS α) := Submodule.normedAddCommGroup _

instance neckC2HolderJetNormedSpace {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    NormedSpace ℝ (NeckC2HolderJet hS α) := Submodule.normedSpace _

instance neckC2HolderJetCompleteSpace {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    CompleteSpace (NeckC2HolderJet hS α) := (isClosed_neckC2JetSubmodule hS α).completeSpace_coe

end Steklov.Realization.Analytic.Neck
