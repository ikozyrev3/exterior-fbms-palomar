module

public import SteklovLean.Realization.Analytic.Holder.CircleIntegral

@[expose] public section

/-! # A complete C²,α carrier on the actual quotient circle
Integral compatibility is closed. Genuine first/second coordinate derivatives
are consequences of that compatibility, with a converse for actual data.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

abbrev CircleC2Ambient (α : ℝ≥0) :=
  C(AddCircle (2 * Real.pi), ℝ) ×
    (C(AddCircle (2 * Real.pi), ℝ) × Source (AddCircle (2 * Real.pi)) α)

def circleC2JetSubmodule (α : ℝ≥0) : Submodule ℝ (CircleC2Ambient α) where
  carrier := {f | ∀ t : ℝ,
    (f.1 (t : AddCircle (2 * Real.pi)) - f.1 0 = circleLiftIntegralCLM t f.2.1) ∧
    (f.2.1 (t : AddCircle (2 * Real.pi)) - f.2.1 0 =
      circleLiftIntegralCLM t (sourceToContinuousCLM α f.2.2))}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro f g hf hg t
    constructor
    · change (f.1 (t : AddCircle (2 * Real.pi)) + g.1 (t : AddCircle (2 * Real.pi))) -
        (f.1 0 + g.1 0) = circleLiftIntegralCLM t (f.2.1 + g.2.1)
      rw [map_add, ← (hf t).1, ← (hg t).1]
      ring
    · change (f.2.1 (t : AddCircle (2 * Real.pi)) + g.2.1 (t : AddCircle (2 * Real.pi))) -
        (f.2.1 0 + g.2.1 0) = circleLiftIntegralCLM t (sourceToContinuousCLM α (f.2.2 + g.2.2))
      rw [map_add, map_add, ← (hf t).2, ← (hg t).2]
      ring
  smul_mem' := by
    intro c f hf t
    constructor
    · change c * f.1 (t : AddCircle (2 * Real.pi)) - c * f.1 0 = circleLiftIntegralCLM t (c • f.2.1)
      rw [map_smul, ← (hf t).1]
      change _ = c * _
      ring
    · change c * f.2.1 (t : AddCircle (2 * Real.pi)) - c * f.2.1 0 =
        circleLiftIntegralCLM t (sourceToContinuousCLM α (c • f.2.2))
      rw [map_smul, map_smul, ← (hf t).2]
      change _ = c * _
      ring

theorem isClosed_circleC2JetSubmodule (α : ℝ≥0) :
    IsClosed (circleC2JetSubmodule α : Set (CircleC2Ambient α)) := by
  change IsClosed {f : CircleC2Ambient α | ∀ t : ℝ,
    (f.1 (t : AddCircle (2 * Real.pi)) - f.1 0 = circleLiftIntegralCLM t f.2.1) ∧
    (f.2.1 (t : AddCircle (2 * Real.pi)) - f.2.1 0 =
      circleLiftIntegralCLM t (sourceToContinuousCLM α f.2.2))}
  simp only [Set.ofPred_forall, Set.ofPred_and]
  apply isClosed_iInter
  intro t
  apply IsClosed.inter
  · apply isClosed_eq
    · exact ((ContinuousMap.evalCLM ℝ (t : AddCircle (2 * Real.pi))).continuous.comp continuous_fst).sub
        ((ContinuousMap.evalCLM ℝ (0 : AddCircle (2 * Real.pi))).continuous.comp continuous_fst)
    · exact (circleLiftIntegralCLM t).continuous.comp (continuous_fst.comp continuous_snd)
  · apply isClosed_eq
    · exact ((ContinuousMap.evalCLM ℝ (t : AddCircle (2 * Real.pi))).continuous.comp (continuous_fst.comp continuous_snd)).sub
        ((ContinuousMap.evalCLM ℝ (0 : AddCircle (2 * Real.pi))).continuous.comp (continuous_fst.comp continuous_snd))
    · exact (circleLiftIntegralCLM t).continuous.comp
        ((sourceToContinuousCLM α).continuous.comp (continuous_snd.comp continuous_snd))

theorem mem_circleC2JetSubmodule_iff {α : ℝ≥0} (f : CircleC2Ambient α) :
    f ∈ circleC2JetSubmodule α ↔
      (∀ t : ℝ, HasDerivAt (fun x : ℝ => f.1 (x : AddCircle (2 * Real.pi)))
        (f.2.1 (t : AddCircle (2 * Real.pi))) t) ∧
      (∀ t : ℝ, HasDerivAt (fun x : ℝ => f.2.1 (x : AddCircle (2 * Real.pi)))
        (values f.2.2 (t : AddCircle (2 * Real.pi))) t) := by
  constructor
  · intro h
    exact ⟨hasDerivAt_circle_of_integral f.1 f.2.1 (fun t => (h t).1),
      hasDerivAt_circle_of_integral f.2.1 (sourceToContinuousCLM α f.2.2) (fun t => (h t).2)⟩
  · rintro ⟨h0, h1⟩ t
    exact ⟨circle_integral_of_hasDerivAt f.1 f.2.1 h0 t,
      circle_integral_of_hasDerivAt f.2.1 (sourceToContinuousCLM α f.2.2) h1 t⟩

abbrev CircleC2Jet (α : ℝ≥0) := circleC2JetSubmodule α

instance circleC2JetNormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (CircleC2Jet α) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := CircleC2Ambient α) (circleC2JetSubmodule α)

instance circleC2JetNormedSpace (α : ℝ≥0) : NormedSpace ℝ (CircleC2Jet α) :=
  Submodule.normedSpace (𝕜 := ℝ) (E := CircleC2Ambient α) (circleC2JetSubmodule α)

instance circleC2JetCompleteSpace (α : ℝ≥0) : CompleteSpace (CircleC2Jet α) :=
  (isClosed_circleC2JetSubmodule α).completeSpace_coe

theorem circleC2Jet_first_hasDerivAt {α : ℝ≥0} (f : CircleC2Jet α) (t : ℝ) :
    HasDerivAt (fun x : ℝ => f.val.1 (x : AddCircle (2 * Real.pi)))
      (f.val.2.1 (t : AddCircle (2 * Real.pi))) t :=
  hasDerivAt_circle_of_integral f.val.1 f.val.2.1 (fun x => (f.property x).1) t

theorem circleC2Jet_second_hasDerivAt {α : ℝ≥0} (f : CircleC2Jet α) (t : ℝ) :
    HasDerivAt (fun x : ℝ => f.val.2.1 (x : AddCircle (2 * Real.pi)))
      (values f.val.2.2 (t : AddCircle (2 * Real.pi))) t :=
  hasDerivAt_circle_of_integral f.val.2.1 (sourceToContinuousCLM α f.val.2.2)
    (fun x => (f.property x).2) t

theorem circleC2Jet_second_norm_le {α : ℝ≥0} (f : CircleC2Jet α) : ‖f.val.2.2‖ ≤ ‖f‖ :=
  (norm_snd_le f.val.2).trans (norm_snd_le f.val)

theorem norm_circleC2Jet_eq {α : ℝ≥0} (f : CircleC2Jet α) :
    ‖f‖ = max ‖f.val.1‖ (max ‖f.val.2.1‖ ‖f.val.2.2‖) := rfl

def circleC2JetOfFunctions {α : ℝ≥0} (f g : C(AddCircle (2 * Real.pi), ℝ))
    (q : Source (AddCircle (2 * Real.pi)) α)
    (hf : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f (x : AddCircle (2 * Real.pi)))
      (g (t : AddCircle (2 * Real.pi))) t)
    (hg : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g (x : AddCircle (2 * Real.pi)))
      (values q (t : AddCircle (2 * Real.pi))) t) : CircleC2Jet α :=
  ⟨(f, g, q), fun t => ⟨circle_integral_of_hasDerivAt f g hf t,
    circle_integral_of_hasDerivAt g (sourceToContinuousCLM α q) hg t⟩⟩

end Steklov.Realization.Analytic.Holder
