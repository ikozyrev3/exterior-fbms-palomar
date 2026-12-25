module

public import SteklovLean.Realization.Analytic.DoublingHalfCutTraces
public import SteklovLean.Realization.Analytic.FilledBoundaryValueNeumann
public import SteklovLean.Realization.Analytic.FilledPhysicalCircleTraceLocal

@[expose] public section

/-! Traces on a half cut whose value error satisfies the corner condition, that is, belongs to the Neumann trace space. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_42b152cc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- As `HalfCutTraces`, and the value error has vanishing angular derivative at the two endpoints. -/
def HalfCutNeumannTraces (α : ℝ≥0) (d t1 θ1 S : ℝ) (u : ℝ × ℝ → ℝ) (v w : NeckHalfAngle → ℝ) (M : ℝ) : Prop :=
  ∃ (V : HalfIntervalC2Jet α) (W : HalfIntervalC1Jet α), V ∈ halfNeumannC2Submodule α ∧ ‖V‖ + ‖W‖ ≤ M ∧
    ∀ x : NeckHalfAngle,
      u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S) =
        v x + V.val.1 x ∧
      filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S u =
        w x + W.val.1 x

variable {α : ℝ≥0} {d t1 θ1 S M M' : ℝ} {u : ℝ × ℝ → ℝ} {v w : NeckHalfAngle → ℝ}


theorem HalfCutNeumannTraces.mono (h : HalfCutNeumannTraces α d t1 θ1 S u v w M) (hM : M ≤ M') :
    HalfCutNeumannTraces α d t1 θ1 S u v w M' := by
  obtain ⟨V, W, h0, h1, h2⟩ := h
  exact ⟨V, W, h0, h1.trans hM, h2⟩

/-- The value part. -/
theorem HalfCutNeumannTraces.value (h : HalfCutNeumannTraces α d t1 θ1 S u v w M) :
    ∃ V : HalfNeumannC2Jet α, ‖V‖ ≤ M ∧ ∀ x : NeckHalfAngle,
      u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S) =
        v x + V.val.val.1 x := by
  obtain ⟨V, W, h0, h1, h2⟩ := h
  exact ⟨⟨V, h0⟩, (le_add_of_nonneg_right (norm_nonneg W)).trans h1, fun x => (h2 x).1⟩

/-- The derivative part. -/
theorem HalfCutNeumannTraces.normal (h : HalfCutNeumannTraces α d t1 θ1 S u v w M) :
    ∃ W : HalfIntervalC1Jet α, ‖W‖ ≤ M ∧ ∀ x : NeckHalfAngle,
      filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S u =
        w x + W.val.1 x := by
  obtain ⟨V, W, h0, h1, h2⟩ := h
  exact ⟨W, (le_add_of_nonneg_left (norm_nonneg V)).trans h1, fun x => (h2 x).2⟩

/-- The corner condition may be checked on the value readings. -/
theorem HalfCutTraces.neumann (h : HalfCutTraces α d t1 θ1 S u v w M)
    (hN : ∀ V : HalfIntervalC2Jet α, (∀ x : NeckHalfAngle,
      u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) (x.val : AddCircle (2 * Real.pi)) S) =
        v x + V.val.1 x) → V ∈ halfNeumannC2Submodule α) :
    HalfCutNeumannTraces α d t1 θ1 S u v w M := by
  obtain ⟨V, W, h1, h2⟩ := h
  exact ⟨V, W, hN V fun x => (h2 x).1, h1, h2⟩

/-- The value trace of a Neumann jet on a half cut around a boundary centre, minus a constant. -/
theorem boundaryValue_sub_constant_mem_neumann {k R : ℝ} (hk : 0 < k) (hklo : 1 / 2 ≤ k) (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (θ0 : ℝ) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ = 0) (K : ℝ) :
    halfCircleC2RestrictionCLM α (filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 U hB - circleC2ConstantJet α K) ∈
      halfNeumannC2Submodule α := by
  apply halfCircleC2Restriction_mem_neumann
  intro right
  have h := filledBoundaryCircleValueJet_endpoint_first_zero hk hklo hR hR1 θ0 hα hα1 U hB right
  change (filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 U hB).val.2.1 _ - 0 = 0
  rw [h, sub_zero]

end Steklov.Realization.Analytic
