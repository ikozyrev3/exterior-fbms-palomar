module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.FilledCentreSchauder
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalCoefficientSources
public import SteklovLean.Realization.Analytic.FilledNativeNeumannJet

@[expose] public section

/-! For lem:lift: the equation of the correction of the lift as a jet on the closed sheet, boundary
circle included, in the form required by `filledCentre_schauder`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_4ef525ec_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {d δ : ℝ} {α : ℝ≥0}

/-- `J_tt + J_θθ + β J_t + V J = Ω (E_tt + E_θθ + 2 sech² E)` for `J = Ω E`, at every point `t ≥ a`. -/
theorem filledNativeCorrectionC2Jet_equation (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (p : FilledCylinder (filledDoublingA d)) :
    let J := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
    values (J.val 3) p + values (J.val 5) p +
        values (filledDoublingGlobalDriftSource hd0 hd hα1) p * values (J.val 1) p +
        values (filledDoublingGlobalPotentialSource hd0 hd hα1) p * values (J.val 0) p =
      filledOmegaRadial d p.1.val * filledWeightedEndJacobi δ C U p := by
  intro J
  set E := filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U with hE
  have hjac := filledCylinderEndC2Jet_jacobi hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U p
  rw [← hE] at hjac
  have j0 : values (J.val 0) p = filledOmegaRadial d p.1.val * values (E.val 0) p := rfl
  have j1 : values (J.val 1) p = filledOmegaRadialFirst d p.1.val * values (E.val 0) p +
      filledOmegaRadial d p.1.val * values (E.val 1) p := rfl
  have j3 : values (J.val 3) p = filledOmegaRadialSecond d p.1.val * values (E.val 0) p +
      2 * (filledOmegaRadialFirst d p.1.val * values (E.val 1) p) +
      filledOmegaRadial d p.1.val * values (E.val 3) p := rfl
  have j5 : values (J.val 5) p = 0 * values (E.val 0) p + 2 * (0 * values (E.val 2) p) +
      filledOmegaRadial d p.1.val * values (E.val 5) p := rfl
  rw [j0, j1, j3, j5, ← hjac, filledDoublingGlobalDriftSource_values,
    filledDoublingGlobalPotentialSource_values]
  unfold filledDoublingGlobalDrift filledDoublingGlobalPotential filledOmegaRadialFirst
    filledOmegaRadialSecond
  ring

/-- The common bound for the Hölder norms of the drift and of the potential. -/
def nativeCoefficientBound : ℝ :=
  max (max (2 * filledDoublingGlobalDriftSize) filledDoublingGlobalDriftLipschitzSize)
    (max (2 * filledDoublingGlobalPotentialSize) filledDoublingGlobalPotentialLipschitzSize)

theorem nativeCoefficientBound_nonneg : 0 ≤ nativeCoefficientBound :=
  filledDoublingGlobalDriftLipschitzSize_nonneg.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The source of the equation of `J`, as a Hölder function on the sheet. -/
def nativeCorrectionSource (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (J : FilledC2HolderJet (filledDoublingA d) α) : FilledCylinderSource (filledDoublingA d) α :=
  J.val 3 + J.val 5 + sourceProduct (filledDoublingGlobalDriftSource hd0 hd hα1) (J.val 1) +
    sourceProduct (filledDoublingGlobalPotentialSource hd0 hd hα1) (J.val 0)

/-- For the correction produced by the solver the source is `k(t)²` times the periodized residual. -/
theorem nativeCorrectionSource_values (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (P : FilledCylinder (filledDoublingA d) → ℝ)
    (hP : ∀ p, filledWeightedEndJacobi δ C U p = filledNativeToCylinderFactor d p.1.val * P p)
    (p : FilledCylinder (filledDoublingA d)) :
    values (nativeCorrectionSource hd0 hd hα1 (filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U)) p =
      filledDoublingScale d p.1.val ^ 2 * P p := by
  refine (filledNativeCorrectionC2Jet_equation hd0 hd hα1 hδ hδ1 C U p).trans ?_
  rw [hP, filledNativeToCylinderFactor, filledOmegaRadial]
  have h : Real.exp (-filledDoublingGlobalLogWeight d p.1.val) *
      Real.exp (filledDoublingGlobalLogWeight d p.1.val) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination filledDoublingScale d p.1.val ^ 2 * P p * h

/-- **Schauder estimate for the correction of the lift around any centre.** The constant depends only on
`α`. The hypotheses are bounds for the correction, its gradient on `t ≤ s + 1`, and `r²` times its source. -/
theorem nativeCorrection_centre_schauder (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ)
      (U : FilledC2HolderJet (filledDoublingA d) α)
      (hR : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ = 0),
      let J := filledNativeCorrectionC2Jet hd0 hd hα1.le hδ hδ1 C U
      let hB := filledNativeCorrectionC2Jet_neumann hd0 hd hα1.le hδ hδ1 C U hR
      ∀ (s θ : ℝ), filledDoublingA d ≤ s → ∀ {a : ℝ} (ha : 0 ≤ a) {T K : ℝ}, 0 < T → T ≤ K →
      129600 * ‖J‖ ≤ K →
      (∀ p : FilledCylinder (filledDoublingA d), p.1.val ≤ s + 1 → |values (J.val 0) p| ≤ T) →
      (∀ p : FilledCylinder (filledDoublingA d), p.1.val ≤ s + 1 → |values (J.val 1) p| ≤ T) →
      (∀ p : FilledCylinder (filledDoublingA d), p.1.val ≤ s + 1 → |values (J.val 2) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6))
          (sourceProduct (logPolarSquare ha hα1.le) (centrePull (filledDoublingA d) s θ ha
            (nativeCorrectionSource hd0 hd hα1.le J)))‖ ≤ T) →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 → ∀ x : Ici a, a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB s θ a).jet ha hα1.le) x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := filledCentre_schauder hα hα1 nativeCoefficientBound_nonneg
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ hd0 hd hδ hδ1 C U hR J hB s θ hs a ha T K hT hTK hK h0 h1 h2 hg
  exact h J hB (filledDoublingGlobalDriftSource hd0 hd hα1.le)
    (filledDoublingGlobalPotentialSource hd0 hd hα1.le) (nativeCorrectionSource hd0 hd hα1.le J)
    ((norm_filledDoublingGlobalDriftSource_le hd0 hd hα1.le).trans (le_max_left _ _))
    ((norm_filledDoublingGlobalPotentialSource_le hd0 hd hα1.le).trans (le_max_right _ _))
    (fun p => rfl) s θ hs ha hT hTK hK h0 h1 h2 hg


end Steklov.Realization.Analytic
