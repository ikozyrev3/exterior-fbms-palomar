module

public import SteklovLean.Realization.Analytic.NeckCompatibleMomentEquation
public import SteklovLean.Realization.Analytic.NeckNonconstantDtNSpectrum

@[expose] public section

/-! Derive slice mean zero from the two actual constant-mode waist gauges. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_35a61a78_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckCompatibleJacobiSlice_zero_source_moment {S : ℝ} {hS : 0 ≤ S} {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (q a b : ℝ)
    (heq : ∀ θ, neckCompatibleJacobiSlice U t θ = q * realCirclePair (2 * Real.pi) 1 a b θ) :
    continuousAngularMomentCLM false 0 (neckCompatibleJacobiSlice U t) = 0 := by
  have he : neckCompatibleJacobiSlice U t = q •
      (⟨realCirclePair (2 * Real.pi) 1 a b, continuous_realCirclePair _ _ _ _⟩ :
        C(AddCircle (2 * Real.pi), ℝ)) := by
    ext θ
    exact heq θ
  rw [he, map_smul]
  change q * angularMoment (2 * Real.pi) (realCirclePair (2 * Real.pi) 1 a b) false 0 = 0
  rw [angularMoment_firstPair_zero, mul_zero]


end Steklov.Realization.Analytic.Neck
