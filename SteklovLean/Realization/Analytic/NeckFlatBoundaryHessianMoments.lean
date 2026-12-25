module

public import SteklovLean.Realization.Analytic.NeckFlatBoundaryHessianSeries
public import SteklovLean.Realization.Analytic.NeckHigherJetSpectrum

@[expose] public section

/-! True Haar moments of the reconstructed interior boundary correction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_c5405465_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalFlatBoundaryHessianPairTerm_moment {α : ℝ≥0} (S : ℝ)
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) (k j : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (globalFlatBoundaryHessianPairTerm S q s j) =
      if j = k then globalFlatBoundaryHessianAmplitude S q sine j s/2 else 0 := by
  change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (j+2)
    (globalFlatBoundaryHessianAmplitude S q false j s)
    (globalFlatBoundaryHessianAmplitude S q true j s)) sine ((k+2 : ℕ) : ℤ) = _
  rw [realCirclePair_moment _ _ _ (by omega) (by omega)]
  by_cases hj : j = k
  · subst j
    cases sine <;> simp
  · have hne : k+2 ≠ j+2 := by omega
    simp only [hne,hj,ite_false]

theorem globalFlatBoundaryHessianCircle_moment {S δ s : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ) (globalFlatBoundaryHessianCircle S q s) =
      ((k+2 : ℕ) : ℝ)^2*globalFlatBoundaryAmplitude S q sine (k+2) s := by
  have h := (continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)).hasSum
    (hasSum_globalFlatBoundaryHessianPairTerm hS hδ hs q)
  simp only [globalFlatBoundaryHessianPairTerm_moment] at h
  have he := h.tsum_eq.symm
  simp only [tsum_ite_eq] at he
  exact he.trans (by unfold globalFlatBoundaryHessianAmplitude; ring)

theorem globalFlatBoundaryHessianCircle_low_moment {S δ s : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ) (globalFlatBoundaryHessianCircle S q s) = 0 := by
  have h := (continuousAngularMomentCLM sine (n.val : ℤ)).hasSum
    (hasSum_globalFlatBoundaryHessianPairTerm hS hδ hs q)
  have hz (k : ℕ) : continuousAngularMomentCLM sine (n.val : ℤ)
      (globalFlatBoundaryHessianPairTerm S q s k) = 0 := by
    change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (k+2)
      (globalFlatBoundaryHessianAmplitude S q false k s)
      (globalFlatBoundaryHessianAmplitude S q true k s)) sine (n.val : ℤ) = 0
    exact realCirclePair_low_moment_zero _ (by omega) _ _ n sine
  have h0 : HasSum (fun _ : ℕ => (0 : ℝ))
      (continuousAngularMomentCLM sine (n.val : ℤ) (globalFlatBoundaryHessianCircle S q s)) := by
    simpa only [hz] using h
  exact h0.unique hasSum_zero

end Steklov.Realization.Analytic.Neck
