module

public import SteklovLean.Realization.Analytic.FilledReflectedFrechetRegularity

@[expose] public section

/-! Uniform actual Hessian and Holder bounds of the joint C2 reflected
height on real angular lifts, including pairs crossing the old boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def filledReflectedPlaneMap (θ : ℝ) : C(ℝ × ℝ,FilledDoubledCylinder) :=
  ⟨fun p => (p.1,((θ+p.2 : ℝ) : AddCircle (2*Real.pi))), by fun_prop⟩

theorem filledReflectedPlaneMap_lipschitz (θ : ℝ) : LipschitzWith 1 (filledReflectedPlaneMap θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change max |p.1-q.1| (dist (((θ+p.2 : ℝ) : AddCircle (2*Real.pi)))
    (((θ+q.2 : ℝ) : AddCircle (2*Real.pi)))) ≤ (1 : ℝ)*max |p.1-q.1| |p.2-q.2|
  rw [one_mul]
  apply max_le_max le_rfl
  rw [dist_eq_norm,← AddCircle.coe_sub,show (θ+p.2)-(θ+q.2)=p.2-q.2 by ring]
  exact QuotientAddGroup.norm_mk_le_norm

def filledReflectedPlaneCoordinateSource {a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (U : FilledC2HolderJet a α) (hB : ∀ φ, filledJetRobinValue 0 U φ=0) (θ : ℝ) (i : Fin 6) :
    Source (ℝ × ℝ) α :=
  nonexpandingSourcePullback (filledReflectedPlaneMap θ) (filledReflectedPlaneMap_lipschitz θ)
    (filledNeumannReflectedCoordinates hα U hB i)

@[simp] theorem filledReflectedPlaneCoordinateSource_values {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ φ, filledJetRobinValue 0 U φ=0)
    (θ : ℝ) (i : Fin 6) (p : ℝ × ℝ) :
    values (filledReflectedPlaneCoordinateSource hα U hB θ i) p =
      filledReflectedCoordinateLift hα U hB θ i p := rfl

theorem norm_filledReflectedPlaneCoordinateSource_le {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ φ, filledJetRobinValue 0 U φ=0)
    (θ : ℝ) (i : Fin 6) : ‖filledReflectedPlaneCoordinateSource hα U hB θ i‖ ≤ 2*‖U‖ :=
  (norm_nonexpandingSourcePullback_le _ _ _).trans
    ((norm_le_pi_norm (filledNeumannReflectedCoordinates hα U hB) i).trans
      (norm_filledNeumannReflectedCoordinates_le hα U hB))


end Steklov.Realization.Analytic
