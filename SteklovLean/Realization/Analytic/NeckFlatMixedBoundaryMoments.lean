module

public import SteklovLean.Realization.Analytic.NeckFlatMixedBoundarySeries
public import SteklovLean.Realization.Analytic.NeckHigherJetSpectrum

@[expose] public section

/-! True Haar moments of the reconstructed interior boundary correction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_aedbd6bd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalFlatMixedBoundaryPairTerm_moment {α : ℝ≥0} (S : ℝ)
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (k j : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (globalFlatMixedBoundaryPairTerm S q s j) =
      if j = k then globalFlatMixedBoundaryAmplitude S q sine j s/2 else 0 := by
  change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (j+2)
    (globalFlatMixedBoundaryAmplitude S q false j s)
    (globalFlatMixedBoundaryAmplitude S q true j s)) sine ((k+2 : ℕ) : ℤ) = _
  rw [realCirclePair_moment _ _ _ (by omega) (by omega)]
  by_cases hj : j = k
  · subst j
    cases sine <;> simp
  · have hne : k+2 ≠ j+2 := by omega
    simp only [hne,hj,ite_false]

theorem globalFlatMixedBoundaryCircle_moment {S δ s : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (globalFlatMixedBoundaryCircle S q s) =
      (if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))*
        flatBoundaryCorrectionFirst ((k+2 : ℕ) : ℝ) S
          (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (globalSourceMomentBounded q (!sine) ((k+2 : ℕ) : ℤ)) (-S))
          (wholeLineFlatGreen ((k+2 : ℕ) : ℝ) (globalSourceMomentBounded q (!sine) ((k+2 : ℕ) : ℤ)) S) s := by
  have h := (continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)).hasSum
    (hasSum_globalFlatMixedBoundaryPairTerm hS hδ hs q)
  simp only [globalFlatMixedBoundaryPairTerm_moment] at h
  have he := h.tsum_eq.symm
  simp only [tsum_ite_eq] at he
  exact he.trans (by unfold globalFlatMixedBoundaryAmplitude; ring)

theorem globalFlatMixedBoundaryCircle_low_moment {S δ s : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ) (globalFlatMixedBoundaryCircle S q s) = 0 := by
  have h := (continuousAngularMomentCLM sine (n.val : ℤ)).hasSum
    (hasSum_globalFlatMixedBoundaryPairTerm hS hδ hs q)
  have hz (k : ℕ) : continuousAngularMomentCLM sine (n.val : ℤ)
      (globalFlatMixedBoundaryPairTerm S q s k) = 0 := by
    change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (k+2)
      (globalFlatMixedBoundaryAmplitude S q false k s)
      (globalFlatMixedBoundaryAmplitude S q true k s)) sine (n.val : ℤ) = 0
    exact realCirclePair_low_moment_zero _ (by omega) _ _ n sine
  have h0 : HasSum (fun _ : ℕ => (0 : ℝ))
      (continuousAngularMomentCLM sine (n.val : ℤ) (globalFlatMixedBoundaryCircle S q s)) := by
    simpa only [hz] using h
  exact h0.unique hasSum_zero

end Steklov.Realization.Analytic.Neck
