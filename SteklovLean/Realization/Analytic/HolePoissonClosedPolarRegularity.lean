module

public import SteklovLean.Realization.Analytic.FilledClosedFrechetRegularity
public import SteklovLean.Realization.Analytic.HoleClosedAnnulusDerivativeReading
public import SteklovLean.Realization.Analytic.HoleFixedCutoffResidual

@[expose] public section

/-! Genuine joint C2 regularity of the actual exterior Poisson function
on the CLOSED physical polar half-plane, including all half-cut endpoints. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_42a46d20_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem contDiffOn_holeClosedPolarValue {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ContDiffOn ℝ 2 (fun p : ℝ×ℝ => holeClosedPolarCoordinate hα hα1 f 0 p.1
      (p.2 : AddCircle (2*Real.pi))) (Ici 1 ×ˢ (univ : Set ℝ)) := by
  have hm : ContDiffOn ℝ 2 (fun p : ℝ×ℝ => (Real.log p.1,p.2)) (Ici 1 ×ˢ (univ : Set ℝ)) :=
    (contDiffOn_fst.log (fun p hp => by have hs : (1 : ℝ)≤p.1 := hp.1; linarith)).prodMk contDiffOn_snd
  have hmap : MapsTo (fun p : ℝ×ℝ => (Real.log p.1,p.2))
      (Ici 1 ×ˢ (univ : Set ℝ)) (Ici 0 ×ˢ (univ : Set ℝ)) :=
    fun p hp => ⟨Real.log_nonneg hp.1,mem_univ _⟩
  have he := (contDiffOn_filledUnitHeight_closed (filledPoissonCompatibleJet hα hα1 f)).comp hm hmap
  simpa only [Function.comp_def,filledUnitCoordinateLift,holeClosedPolarCoordinate,zero_add] using he

theorem contDiffOn_holeExteriorPoissonPolar_closed {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ContDiffOn ℝ 2 (fun p : ℝ×ℝ => holeExteriorPoissonValue R f.val.1 p.1
      (p.2 : AddCircle (2*Real.pi))) (Ici R ×ˢ (univ : Set ℝ)) := by
  have hm : ContDiffOn ℝ 2 (fun p : ℝ×ℝ => (p.1/R,p.2)) (Ici R ×ˢ (univ : Set ℝ)) :=
    (contDiffOn_fst.div_const R).prodMk contDiffOn_snd
  have hmap : MapsTo (fun p : ℝ×ℝ => (p.1/R,p.2))
      (Ici R ×ˢ (univ : Set ℝ)) (Ici 1 ×ˢ (univ : Set ℝ)) :=
    fun p hp => ⟨(one_le_div hR).mpr hp.1,mem_univ _⟩
  apply ((contDiffOn_holeClosedPolarValue hα hα1 f).comp hm hmap).congr
  intro p hp
  have he := holeClosedPolarCoordinate_value hR ((one_le_div hR).mpr hp.1) hα hα1 f
    (p.2 : AddCircle (2*Real.pi))
  rw [mul_div_cancel₀ _ hR.ne'] at he
  exact he.symm

theorem contDiffOn_holeFixedCutoffPolar_closed {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) :
    ContDiffOn ℝ 2 (fun p : ℝ×ℝ => holeFixedCutoffValue R f.val.1 p.1
      (p.2 : AddCircle (2*Real.pi))) (Ici R ×ˢ (univ : Set ℝ)) := by
  have hχ : ContDiffOn ℝ 2 (fun p : ℝ×ℝ => filledRadialCutoffDerivative 0 p.1)
      (Ici R ×ˢ (univ : Set ℝ)) := by
    exact ((filledRadialCutoffProfile.contDiff : ContDiff ℝ 2 _).comp contDiff_fst).contDiffOn
  exact hχ.mul (contDiffOn_holeExteriorPoissonPolar_closed hR hα hα1 f)

end Steklov.Realization.Analytic
