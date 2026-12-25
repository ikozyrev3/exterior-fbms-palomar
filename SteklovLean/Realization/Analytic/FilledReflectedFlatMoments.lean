module

public import SteklovLean.Realization.Analytic.FilledNeumannReflectedCoordinates
public import SteklovLean.Realization.Analytic.FilledReflectedEquation
public import SteklovLean.Realization.Analytic.WholeCylinderCompatibleMoments

@[expose] public section

/-! The actual reflected Neumann height satisfies the bounded whole-cylinder
modal Green representation, with its genuine reflected Laplacian Source. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledReflectedCoordinates_laplacian_identity {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) :
    wholeCylinderSourceLaplacian (filledNeumannReflectedCoordinates hα U hB) =
      filledReflectedFlatLaplacianSource U := by
  apply source_ext
  intro p
  rfl


end Steklov.Realization.Analytic
