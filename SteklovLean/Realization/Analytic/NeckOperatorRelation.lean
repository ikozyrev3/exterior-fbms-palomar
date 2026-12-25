module

public import SteklovLean.Realization.Analytic.NeckSolutionOperator

@[expose] public section

/-! **The necks of the operator of def:broken.** The equations of a finite family of necks, with sources, gauges and converted traces, say that
the sources and gauges are the image of the heights and source coefficients under a continuous linear map, and so are the traces. The norms of
these maps do not depend on the lengths of the necks. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface MeasureTheory
local instance localInstance_ae88044b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section family
variable {EF EH : Type} {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (α : ℝ≥0)

/-- Heights and source coefficients of all necks. -/
abbrev NeckHeights : Type := (∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α) × (EF → ℝ × ℝ) ×
  (∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α) × (EH → ℝ)
/-- Sources and gauges of all necks. -/
abbrev NeckData (SF : EF → ℝ) (SH : EH → ℝ) (α : ℝ≥0) : Type := (∀ e, AngularSource (SF e) α) × (EF → ℝ × ℝ) × (∀ e, HalfAngularSource (SH e) α) × (EH → ℝ)

variable [Fintype EF] [Fintype EH]

section instances
set_option synthInstance.maxHeartbeats 200000
instance : NormedAddCommGroup (NeckHeights hF hH α) := inferInstance
instance : NormedSpace ℝ (NeckHeights hF hH α) := inferInstance
instance : Module ℝ (NeckHeights hF hH α) := NormedSpace.toModule
instance : SMul ℝ (NeckHeights hF hH α) := Module.toDistribMulAction.toSMul
instance : Add (NeckHeights hF hH α) := AddCommGroup.toAddGroup.toAdd
instance : NormedAddCommGroup (NeckData SF SH α) := inferInstance
instance : NormedSpace ℝ (NeckData SF SH α) := inferInstance
instance : Module ℝ (NeckData SF SH α) := NormedSpace.toModule
instance : SMul ℝ (NeckData SF SH α) := Module.toDistribMulAction.toSMul
instance : Add (NeckData SF SH α) := AddCommGroup.toAddGroup.toAdd
end instances

variable {α}

/-- The values of a height at an end, converted to the upward normal of the sheet. -/
def neckValueAt : ∀ j, NeckHeights hF hH α → MixV (EF × Bool) (EH × Bool) α j
  | .inl p => fun x => (endSign p.2 • neckC2HeightTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (x.1 p.1) :
      CircleC2Jet α)
  | .inr p => fun x => (endSign p.2 • neckHalfC2HeightTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2)
      (x.2.2.1 p.1) : HalfNeumannC2Jet α)
/-- The outgoing derivatives at an end, converted. -/
def neckNormalAt : ∀ j, NeckHeights hF hH α → MixT (EF × Bool) (EH × Bool) α j
  | .inl p => fun x => (endSign p.2 • neckC2NormalTraceCLM (neckDN_pos (hF p.1)) α p.2 (x.1 p.1) : CircleC1Jet α)
  | .inr p => fun x => (endSign p.2 • neckHalfC1NormalTraceCLM (neckDN_pos (hH p.1)) α p.2 (x.2.2.1 p.1) : HalfNeumannC1Jet α)

theorem smul_map_combination {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    (s c : ℝ) (x x' : X) : s • T (c • x + x') = c • (s • T x) + s • T x' := by rw [map_add, map_smul, smul_add, smul_comm s c]

theorem neckValueAt_combination : ∀ j (c : ℝ) (x x' : NeckHeights hF hH α),
    neckValueAt hF hH j (c • x + x') = c • neckValueAt hF hH j x + neckValueAt hF hH j x'
  | .inl p => fun c x x' => smul_map_combination (neckC2HeightTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2))
      (endSign p.2) c (x.1 p.1) (x'.1 p.1)
  | .inr p => fun c x x' => smul_map_combination (neckHalfC2HeightTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2))
      (endSign p.2) c (x.2.2.1 p.1) (x'.2.2.1 p.1)
theorem neckNormalAt_combination : ∀ j (c : ℝ) (x x' : NeckHeights hF hH α),
    neckNormalAt hF hH j (c • x + x') = c • neckNormalAt hF hH j x + neckNormalAt hF hH j x'
  | .inl p => fun c x x' => smul_map_combination (neckC2NormalTraceCLM (neckDN_pos (hF p.1)) α p.2) (endSign p.2) c (x.1 p.1) (x'.1 p.1)
  | .inr p => fun c x x' => smul_map_combination (neckHalfC1NormalTraceCLM (neckDN_pos (hH p.1)) α p.2) (endSign p.2) c (x.2.2.1 p.1) (x'.2.2.1 p.1)

variable (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1)

/-- **`ℒ_cat u - Ψ z` and the gauges on all necks.** -/
def neckOperator : NeckHeights hF hH α → NeckData SF SH α := fun x =>
  (fun e => neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 (x.1 e) - articleBrokenFullCoreProfileCLM χ α hα1 (x.2.1 e),
    fun e => fullGaugeCLM (neckDN_pos (hF e)) (x.1 e),
    fun e => articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) α hα1 (x.2.2.1 e) - articleBrokenHalfCoreProfileCLM χ α hα1 (x.2.2.2 e),
    fun e => halfGaugeCLM (neckDN_pos (hH e)) (x.2.2.1 e))

theorem sub_map_combination {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (T' : X' →L[ℝ] Y) (c : ℝ) (x x' : X) (z z' : X') :
    T (c • x + x') - T' (c • z + z') = c • (T x - T' z) + (T x' - T' z') := by
  rw [map_add, map_smul, map_add, map_smul, smul_sub]
  abel

theorem neckOperator_combination (c : ℝ) (x x' : NeckHeights hF hH α) :
    neckOperator hF hH χ hα1 (c • x + x') = c • neckOperator hF hH χ hα1 x + neckOperator hF hH χ hα1 x' :=
  Prod.ext (funext fun e => sub_map_combination (neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1) (articleBrokenFullCoreProfileCLM χ α hα1) c
      (x.1 e) (x'.1 e) (x.2.1 e) (x'.2.1 e))
    (Prod.ext (funext fun e => ((fullGaugeCLM (neckDN_pos (hF e))).map_add _ _).trans (congrArg (· + _) ((fullGaugeCLM _).map_smul c (x.1 e))))
      (Prod.ext (funext fun e => sub_map_combination (articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) α hα1)
          (articleBrokenHalfCoreProfileCLM χ α hα1) c (x.2.2.1 e) (x'.2.2.1 e) (x.2.2.2 e) (x'.2.2.2 e))
        (funext fun e => ((halfGaugeCLM (neckDN_pos (hH e))).map_add _ _).trans (congrArg (· + _) ((halfGaugeCLM _).map_smul c (x.2.2.1 e))))))

omit [Fintype EF] [Fintype EH] in
/-- **The equations of the necks are the values of these maps.** -/
theorem isNeckFamilyInhomogeneous_iff {x : NeckHeights hF hH α} {y : NeckData SF SH α} {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j}
    {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j} :
    IsNeckFamilyInhomogeneous χ hF hH y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 v t ↔
      neckOperator hF hH χ hα1 x = y ∧ (fun j => neckValueAt hF hH j x) = v ∧ (fun j => neckNormalAt hF hH j x) = t := by
  constructor
  · intro h
    have h1 := fun e => (isFullNeckSolution_iff (neckDN_pos (hF e)) χ hα1).mp (h.full e)
    have h2 := fun e => (isHalfNeckSolution_iff (neckDN_pos (hH e)) χ hα1).mp (h.half e)
    refine ⟨Prod.ext (funext fun e => (h1 e).1) (Prod.ext (funext fun e => (h1 e).2) (Prod.ext (funext fun e => (h2 e).1) (funext fun e => (h2 e).2))),
      funext fun j => mixV_injective j (funext fun a => ?_), funext fun j => ?_⟩
    · match j with
      | .inl p => exact h.traces.fullValue p.1 p.2 a
      | .inr p => exact h.traces.halfValue p.1 p.2 a
    · match j with
      | .inl p => exact h.traces.fullNormal p.1 p.2
      | .inr p => exact h.traces.halfNormal p.1 p.2
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨fun e => (isFullNeckSolution_iff (neckDN_pos (hF e)) χ hα1).mpr ⟨rfl, rfl⟩,
      fun e => (isHalfNeckSolution_iff (neckDN_pos (hH e)) χ hα1).mpr ⟨rfl, rfl⟩,
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

end family


end Steklov.Realization.Analytic
