module

public import SteklovLean.Realization.Analytic.NeckC2HolderJet
public import SteklovLean.Realization.Analytic.NeckPoissonRestriction
public import SteklovLean.Realization.Analytic.NeckPoissonTranslatedCurves
public import SteklovLean.Realization.Analytic.NeckRadialInteriorCompatibility

@[expose] public section

/-! # Genuine closed compatibility of the restricted full Poisson jet -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_8b9af0b2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem leftNeckPoissonAmbientCLM_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f : CircleC2Jet α) :
    leftNeckPoissonAmbientCLM S hα0 hα1 f ∈ neckC2JetSubmodule hS α := by
  let U := leftNeckPoissonAmbientCLM S hα0 hα1 f
  have hv := leftNeckPoissonAmbientCLM_values S hα0 hα1 f
  have hp (t : Icc (-S) S) : 0 ≤ S+t.val := by linarith [t.property.1]
  apply (mem_neckC2JetSubmodule_iff hS U).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply neckRadialCompatible_of_interior hS U.1 U.2.1
    intro φ
    refine ⟨halfCylinderTranslatedCurve (halfCylinderPoisson f.val.1) S φ,
      halfCylinderTranslatedCurve (halfCylinderPoissonJetRadial f) S φ, ?_, ?_, ?_⟩
    · intro t
      exact (hv (t,φ)).1 |>.trans (halfCylinderTranslatedCurve_eq_field _ S φ (hp t)).symm
    · intro t
      exact (hv (t,φ)).2.1 |>.trans (halfCylinderTranslatedCurve_eq_field _ S φ (hp t)).symm
    · intro x hx
      exact hasDerivAt_translatedPoissonJetValue f S φ (by linarith [hx.1])
  · apply neckRadialCompatible_of_interior hS U.2.1 U.2.2.2.1
    intro φ
    refine ⟨halfCylinderTranslatedCurve (halfCylinderPoissonJetRadial f) S φ,
      halfCylinderTranslatedCurve (halfCylinderPoissonJetSecondRadial f) S φ, ?_, ?_, ?_⟩
    · intro t
      exact (hv (t,φ)).2.1 |>.trans (halfCylinderTranslatedCurve_eq_field _ S φ (hp t)).symm
    · intro t
      exact (hv (t,φ)).2.2.2.1 |>.trans (halfCylinderTranslatedCurve_eq_field _ S φ (hp t)).symm
    · intro x hx
      exact hasDerivAt_translatedPoissonJetRadial f S φ (by linarith [hx.1])
  · apply neckRadialCompatible_of_interior hS U.2.2.1 U.2.2.2.2.1
    intro φ
    refine ⟨halfCylinderTranslatedCurve (halfCylinderPoisson f.val.2.1) S φ,
      halfCylinderTranslatedCurve (halfCylinderPoissonJetMixed hα0 f) S φ, ?_, ?_, ?_⟩
    · intro t
      exact (hv (t,φ)).2.2.1 |>.trans (halfCylinderTranslatedCurve_eq_field _ S φ (hp t)).symm
    · intro t
      exact (hv (t,φ)).2.2.2.2.1 |>.trans (halfCylinderTranslatedCurve_eq_field _ S φ (hp t)).symm
    · intro x hx
      exact hasDerivAt_translatedPoissonJetFirst hα0 f S φ (by linarith [hx.1])
  · apply neckAngularCompatible_of_hasDerivAt S U.1 U.2.2.1
    intro t θ
    let T : Ici (0 : ℝ) := ⟨S+t.val,hp t⟩
    have he : (fun x : ℝ => values U.1 (t,(x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => halfCylinderPoisson f.val.1 (T,(x : AddCircle (2 * Real.pi)))) := by
      funext x
      exact (hv (t,(x : AddCircle (2 * Real.pi)))).1
    rw [he,(hv (t,(θ : AddCircle (2 * Real.pi)))).2.2.1]
    exact halfCylinderPoisson_jet_first f T θ
  · apply neckAngularCompatible_of_hasDerivAt S U.2.1 U.2.2.2.2.1
    intro t θ
    let T : Ici (0 : ℝ) := ⟨S+t.val,hp t⟩
    have he : (fun x : ℝ => values U.2.1 (t,(x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => halfCylinderPoissonJetRadial f (T,(x : AddCircle (2 * Real.pi)))) := by
      funext x
      exact (hv (t,(x : AddCircle (2 * Real.pi)))).2.1
    rw [he,(hv (t,(θ : AddCircle (2 * Real.pi)))).2.2.2.2.1]
    exact hasDerivAt_halfCylinderPoissonJetRadial_angular hα0 f T θ
  · apply neckAngularCompatible_of_hasDerivAt S U.2.2.1 U.2.2.2.2.2
    intro t θ
    let T : Ici (0 : ℝ) := ⟨S+t.val,hp t⟩
    have he : (fun x : ℝ => values U.2.2.1 (t,(x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => halfCylinderPoisson f.val.2.1 (T,(x : AddCircle (2 * Real.pi)))) := by
      funext x
      exact (hv (t,(x : AddCircle (2 * Real.pi)))).2.2.1
    rw [he,(hv (t,(θ : AddCircle (2 * Real.pi)))).2.2.2.2.2]
    exact halfCylinderPoisson_jet_second f T θ

end Steklov.Realization.Analytic.Neck
