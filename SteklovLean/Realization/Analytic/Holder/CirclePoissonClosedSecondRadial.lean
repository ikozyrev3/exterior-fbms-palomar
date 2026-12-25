module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHarmonic

@[expose] public section

/-! # Closed second-radial component for original compatible angular jets
The field is identified with the actual second radial derivative in the
interior by the proved cylinder equation. Boundary first/mixed regularity
is not asserted here.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_f726872e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The proved continuous extension of the actual interior second radial
component, constructed from the original second angular derivative. -/
def halfCylinderPoissonJetSecondRadial {α : ℝ≥0} (f : CircleC2Jet α) :
    C(Ici (0 : ℝ) × AddCircle (2 * Real.pi), ℝ) :=
  -halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2)

theorem halfCylinderPoissonJetSecondRadial_eq {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (ht : 0 < t.val) (θ : AddCircle (2 * Real.pi)) :
    logarithmicPoissonSecondRadial f.val.1 t.val θ =
      halfCylinderPoissonJetSecondRadial f (t, θ) := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change logarithmicPoissonSecondRadial f.val.1 t.val (θ : AddCircle (2 * Real.pi)) =
    -logarithmicPoissonValue (sourceToContinuousCLM α f.val.2.2) t.val (θ : AddCircle (2 * Real.pi))
  exact logarithmicPoissonSecondRadial_eq_neg f.val.1 f.val.2.1
    (sourceToContinuousCLM α f.val.2.2) (circleC2Jet_first_hasDerivAt f)
    (circleC2Jet_second_hasDerivAt f) ht θ

@[simp] theorem halfCylinderPoissonJetSecondRadial_boundary {α : ℝ≥0} (f : CircleC2Jet α)
    (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetSecondRadial f (⟨0, by simp⟩, θ) = -values f.val.2.2 θ := by
  change -halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2) (⟨0, by simp⟩, θ) = _
  rw [halfCylinderPoisson_boundary]
  rfl

theorem abs_halfCylinderPoissonJetSecondRadial_le {α : ℝ≥0} (f : CircleC2Jet α)
    (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoissonJetSecondRadial f p| ≤ ‖f‖ := by
  have hq : ‖sourceToContinuousCLM α f.val.2.2‖ ≤ ‖f.val.2.2‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro θ
    exact abs_values_le_norm f.val.2.2 θ
  change |-halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2) p| ≤ ‖f‖
  rw [abs_neg]
  exact (abs_halfCylinderPoisson_le _ p).trans (hq.trans (circleC2Jet_second_norm_le f))


/-- Actual interior radial differentiation attains the constructed closed
second-radial field; no derivative field is assumed of the input. -/
theorem hasDerivAt_logarithmicPoissonRadial_jet {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (ht : 0 < t.val) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x : ℝ => logarithmicPoissonRadial f.val.1 x θ)
      (halfCylinderPoissonJetSecondRadial f (t, θ)) t.val := by
  rw [← halfCylinderPoissonJetSecondRadial_eq f t ht θ]
  exact hasDerivAt_logarithmicPoissonRadial f.val.1 ht θ

end Steklov.Realization.Analytic.Holder
