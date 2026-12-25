module

public import SteklovLean.Realization.Analytic.Holder.IntervalIntegral
public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! # Complete compatible second-order jets on a closed interval
The value and first derivative are bounded continuous functions, and the second
derivative belongs to the complete Hölder source carrier. Integral identities
express compatibility. Closedness proves completeness of this jet carrier.
The derivative interpretation is a separate theorem, not an assumed field.
-/

open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

abbrev JetAmbient (a b : ℝ) (α : ℝ≥0) :=
  (Interval a b →ᵇ ℝ) × ((Interval a b →ᵇ ℝ) × Source (Interval a b) α)

def jetSubmodule {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) : Submodule ℝ (JetAmbient a b α) where
  carrier := {f | ∀ x y : Interval a b,
    (f.1 y - f.1 x = intervalIntegralCLM hab x y f.2.1) ∧
    (f.2.1 y - f.2.1 x = intervalIntegralCLM hab x y (values f.2.2))}
  zero_mem' := by
    intro x y
    constructor <;> simp [values, intervalIntegralCLM, intervalIntegralLinear, intervalExtension]
  add_mem' := by
    intro f g hf hg x y
    constructor
    · change (f.1 y + g.1 y) - (f.1 x + g.1 x) = intervalIntegralCLM hab x y (f.2.1 + g.2.1)
      rw [map_add, ← (hf x y).1, ← (hg x y).1]
      ring
    · change (f.2.1 y + g.2.1 y) - (f.2.1 x + g.2.1 x) =
        intervalIntegralCLM hab x y (values f.2.2 + values g.2.2)
      rw [map_add, ← (hf x y).2, ← (hg x y).2]
      ring
  smul_mem' := by
    intro c f hf x y
    constructor
    · change c * f.1 y - c * f.1 x = intervalIntegralCLM hab x y (c • f.2.1)
      rw [map_smul, ← (hf x y).1]
      change c * f.1 y - c * f.1 x = c * (f.1 y - f.1 x)
      ring
    · change c * f.2.1 y - c * f.2.1 x = intervalIntegralCLM hab x y (c • values f.2.2)
      rw [map_smul, ← (hf x y).2]
      change c * f.2.1 y - c * f.2.1 x = c * (f.2.1 y - f.2.1 x)
      ring

theorem isClosed_jetSubmodule {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    IsClosed (jetSubmodule hab α : Set (JetAmbient a b α)) := by
  change IsClosed {f : JetAmbient a b α | ∀ x y : Interval a b,
    (f.1 y - f.1 x = intervalIntegralCLM hab x y f.2.1) ∧
    (f.2.1 y - f.2.1 x = intervalIntegralCLM hab x y (values f.2.2))}
  simp only [Set.ofPred_forall, Set.ofPred_and]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  apply IsClosed.inter
  · apply isClosed_eq
    · exact ((BoundedContinuousFunction.evalCLM ℝ y).continuous.comp continuous_fst).sub
        ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_fst)
    · exact (intervalIntegralCLM hab x y).continuous.comp (continuous_fst.comp continuous_snd)
  · apply isClosed_eq
    · exact ((BoundedContinuousFunction.evalCLM ℝ y).continuous.comp (continuous_fst.comp continuous_snd)).sub
        ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp (continuous_fst.comp continuous_snd))
    · have hv : Continuous (fun f : Source (Interval a b) α => values f) :=
        continuous_fst.comp continuous_subtype_val
      exact (intervalIntegralCLM hab x y).continuous.comp (hv.comp (continuous_snd.comp continuous_snd))

/-- Normed compatible jets; the norm is max of the two sup norms and source norm. -/
abbrev IntervalJet {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) := jetSubmodule hab α

instance intervalJetNormedAddCommGroup {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    NormedAddCommGroup (IntervalJet hab α) := Submodule.normedAddCommGroup (𝕜 := ℝ) (E := JetAmbient a b α) (jetSubmodule hab α)

instance intervalJetNormedSpace {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    NormedSpace ℝ (IntervalJet hab α) := Submodule.normedSpace (𝕜 := ℝ) (E := JetAmbient a b α) (jetSubmodule hab α)

instance intervalJetCompleteSpace {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    CompleteSpace (IntervalJet hab α) := (isClosed_jetSubmodule hab α).completeSpace_coe

end Steklov.Realization.Analytic.Holder
