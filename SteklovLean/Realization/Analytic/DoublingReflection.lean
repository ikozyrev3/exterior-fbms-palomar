module

public import SteklovLean.Realization.Analytic.DoublingSurfaceFamily
public import SteklovLean.Realization.Analytic.ForceFactors
public import SteklovLean.Realization.Analytic.MixedReflection

@[expose] public section

/-! **The doublings are symmetric.** For every force `F` the reflection `θ ↦ -θ` maps the centre `i` of the doubling to the centre `-i`, the marks of the two sheets and the lengths of the necks are preserved (`doubling_reflection`): the reference configuration has the
reflection symmetry assumed in `IsReferenceSolution.reflectMixed`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_0afaaa77_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Circ" => AddCircle (2 * Real.pi)

/-- `i ↦ -i` on the residues modulo `n`. -/
def negIndex (n : ℕ) [NeZero n] (i : Fin n) : Fin n := (residueEquiv n).symm (-residueEquiv n i)

theorem residue_negIndex {n : ℕ} [NeZero n] (i : Fin n) : residue n (negIndex n i) = -residue n i := (residueEquiv n).apply_symm_apply _

theorem negIndex_negIndex {n : ℕ} [NeZero n] (i : Fin n) : negIndex n (negIndex n i) = i := by
  unfold negIndex
  rw [Equiv.apply_symm_apply, neg_neg, Equiv.symm_apply_apply]


variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ}

/-- The sheets of the doubling are symmetric under `θ ↦ -θ`, for all radii `κ` and matrices `G`. -/
theorem doubling_sheet_reflection (hd : 0 < d) (hd1 : d ≤ 1 / 2) (α : ℝ≥0) (δ : ℝ) (z : AdmissibleCriticalDoublingCoordinates γ b d) (κ : Fin γ ⊕ Fin b → ℝ) (G : (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) :
    ((doublingSheetBase γ b hd hd1 α δ).sheet (doublingSheetMarks z κ G)).T.IsMixedReflection 0 (negIndex γ) (negIndex b) := by
  obtain ⟨-, -, h3, h4, -⟩ := referenceData_reflected z
  have r (θ : Circ) : ((Real.Angle.toReal θ : ℝ) : Circ) = θ := Real.Angle.coe_toReal θ
  refine ⟨fun k => ?_, fun k => ?_, fun j => ?_, negIndex_negIndex, negIndex_negIndex⟩
  · refine Subtype.ext ?_
    change (((ForceBallField.referenceData γ b d z).fullPole (residue γ (negIndex γ k))).val.1 : ℝ) = ((ForceBallField.referenceData γ b d z).fullPole (residue γ k)).val.1
    rw [residue_negIndex, h3]
    rfl
  · change ((Real.Angle.toReal ((ForceBallField.referenceData γ b d z).fullPole (residue γ (negIndex γ k))).val.2 : ℝ) : Circ) = ((0 - Real.Angle.toReal ((ForceBallField.referenceData γ b d z).fullPole (residue γ k)).val.2 : ℝ) : Circ)
    rw [zero_sub, AddCircle.coe_neg, r, r, residue_negIndex, h3]
    rfl
  · change ((Real.Angle.toReal ((ForceBallField.referenceData γ b d z).boundaryAngle (residue b (negIndex b j))) : ℝ) : Circ) = ((0 - Real.Angle.toReal ((ForceBallField.referenceData γ b d z).boundaryAngle (residue b j)) : ℝ) : Circ)
    rw [zero_sub, AddCircle.coe_neg, r, r, residue_negIndex, h4]

/-- The lengths of the necks at the centres `i` and `-i` are equal. -/
theorem neckLen_negIndex (hd : 0 < d) {F : IndependentDoublingForces γ b} {z : AdmissibleCriticalDoublingCoordinates γ b d} (hz : z.val = input γ b (branchRadius γ b) d F) :
    (∀ e, neckLen γ b hd F (.inl (negIndex γ e)) = neckLen γ b hd F (.inl e)) ∧ ∀ e, neckLen γ b hd F (.inr (negIndex b e)) = neckLen γ b hd F (.inr e) := by
  have hz' : z.val = forcedCoordinates γ b (branchRadius γ b) d F := hz
  obtain ⟨h1, -, -, h2, -⟩ := z.property.2.1.2.2.1
  rw [hz'] at h1 h2
  constructor
  · intro e
    refine congrArg (fun w => stackingCutLength (-Real.log (referenceWaist γ b d)) (finiteDoublingWaistScale (doublingVarsigma (forcedCoordinates γ b (branchRadius γ b) d F)) d / referenceWaist γ b d * w)) ?_
    change doublingFullWeight _ (residue γ (negIndex γ e)) = doublingFullWeight _ (residue γ e)
    rw [residue_negIndex, h1]
  · intro e
    refine congrArg (fun w => stackingCutLength (-Real.log (referenceWaist γ b d)) (finiteDoublingWaistScale (doublingVarsigma (forcedCoordinates γ b (branchRadius γ b) d F)) d / referenceWaist γ b d * w)) ?_
    change doublingBoundaryWeight _ (residue b (negIndex b e)) = doublingBoundaryWeight _ (residue b e)
    rw [residue_negIndex, h2]

/-- **The reflection symmetry of the reference configuration of a doubling** with the force `F`. -/
theorem doubling_reflection (hd : 0 < d) (hd1 : d ≤ 1 / 2) (α : ℝ≥0) (δ : ℝ) {F : IndependentDoublingForces γ b} {z : AdmissibleCriticalDoublingCoordinates γ b d} (hz : z.val = input γ b (branchRadius γ b) d F)
    (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) :
    IsMixedBrokenReflection (fun e => neckLen γ b hd F (.inl e)) (fun e => neckLen γ b hd F (.inr e)) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (doublingSheetMarks z (κ r) (G r))).T) (doublingEquiv γ) (doublingEquiv b)
      (negIndex γ) (negIndex b) (fun _ => 0) (fun _ => negIndex γ) (fun _ => negIndex b) where
  lengthF := (neckLen_negIndex hd hz).1
  lengthH := (neckLen_negIndex hd hz).2
  sheet r := doubling_sheet_reflection hd hd1 α δ z (κ r) (G r)
  compatF _ _ := rfl
  compatH _ _ := rfl


end Steklov.Realization.Analytic
