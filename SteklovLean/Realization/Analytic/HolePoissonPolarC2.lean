module

public import SteklovLean.Realization.Analytic.HoleFixedCutoffResidual
public import SteklovLean.Realization.Analytic.NeckContinuousPartials

@[expose] public section

/-! Genuine joint local C2 regularity of the actual Poisson seed and fixed
cutoff in real polar coordinates, derived from all actual coordinate derivatives. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_30c233b9_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem continuousOn_realCircleLift {F : ℝ → AddCircle (2*Real.pi) → ℝ}
    (hF : Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2*Real.pi) => F p.1.val p.2)) :
    ContinuousOn (fun p : ℝ × ℝ => F p.1 (p.2 : AddCircle (2*Real.pi)))
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  rw [continuousOn_iff_continuous_restrict]
  have hθ : Continuous (fun p : {q : ℝ × ℝ // q∈Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)} =>
      (p.val.2 : AddCircle (2*Real.pi))) := by fun_prop
  exact hF.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
    (fun p => p.property.1)).prodMk hθ)

theorem continuous_logarithmicPoissonValue_open (F : C(AddCircle (2*Real.pi),ℝ)) :
    Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2*Real.pi) => logarithmicPoissonValue F p.1.val p.2) := by
  have hm : Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2*Real.pi) =>
      ((⟨p.1.val,(show 0≤p.1.val from le_of_lt p.1.property)⟩ : Ici (0 : ℝ)),p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  exact (halfCylinderPoisson F).continuous.comp hm

theorem contDiffOn_logarithmicPoissonValue {α : ℝ≥0} (f : CircleC2Jet α) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => logarithmicPoissonValue f.val.1 p.1
      (p.2 : AddCircle (2*Real.pi))) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  apply contDiffOn_two_of_continuous_coordinate_seconds (isOpen_Ioi.prod isOpen_univ)
    (g := fun p => logarithmicPoissonRadial f.val.1 p.1 (p.2 : AddCircle (2*Real.pi)))
    (h := fun p => logarithmicPoissonValue f.val.2.1 p.1 (p.2 : AddCircle (2*Real.pi)))
    (continuousOn_realCircleLift (continuous_logarithmicPoissonSecondRadial f.val.1))
    (continuousOn_realCircleLift (continuous_logarithmicPoissonRadial f.val.2.1))
    (continuousOn_realCircleLift (continuous_logarithmicPoissonRadial f.val.2.1))
    (continuousOn_realCircleLift (continuous_logarithmicPoissonValue_open (sourceToContinuousCLM α f.val.2.2)))
  · intro p hp; simpa only using! hasDerivAt_logarithmicPoissonValue f.val.1 hp.1 (p.2 : AddCircle (2*Real.pi))
  · intro p _; exact hasDerivAt_logarithmicPoissonValue_angle f.val.1 f.val.2.1 (circleC2Jet_first_hasDerivAt f) p.1 p.2
  · intro p hp; simpa only using! hasDerivAt_logarithmicPoissonRadial f.val.1 hp.1 (p.2 : AddCircle (2*Real.pi))
  · intro p hp; exact hasDerivAt_logarithmicPoissonRadial_angle f.val.1 f.val.2.1 (circleC2Jet_first_hasDerivAt f) hp.1 p.2
  · intro p hp; simpa only using! hasDerivAt_logarithmicPoissonValue f.val.2.1 hp.1 (p.2 : AddCircle (2*Real.pi))
  · intro p _; exact hasDerivAt_logarithmicPoissonValue_angle f.val.2.1
      (sourceToContinuousCLM α f.val.2.2) (circleC2Jet_second_hasDerivAt f) p.1 p.2

theorem contDiffAt_holeExteriorPoissonPolar {R : ℝ} (hR : 0<R) {α : ℝ≥0} (f : CircleC2Jet α)
    {p : ℝ × ℝ} (hp : R<p.1) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => holeExteriorPoissonValue R f.val.1 q.1
      (q.2 : AddCircle (2*Real.pi))) p := by
  have hr : 0<p.1/R := div_pos (hR.trans hp) hR
  have ht : 0<Real.log (p.1/R) := Real.log_pos ((one_lt_div hR).mpr hp)
  have hg := (contDiffOn_logarithmicPoissonValue f).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (Real.log (p.1/R),p.2)∈Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ _⟩))
  have hm : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (Real.log (q.1/R),q.2)) p :=
    ((contDiffAt_fst.div_const R).log hr.ne').prodMk contDiffAt_snd
  exact hg.comp p hm

theorem contDiffAt_holeFixedCutoffPolar {R : ℝ} (hR : 0<R) {α : ℝ≥0} (f : CircleC2Jet α)
    {p : ℝ × ℝ} (hp : R<p.1) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => holeFixedCutoffValue R f.val.1 q.1
      (q.2 : AddCircle (2*Real.pi))) p := by
  have hχ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => filledRadialCutoffDerivative 0 q.1) p := by
    change ContDiffAt ℝ 2 (fun q : ℝ × ℝ => filledRadialCutoffProfile q.1) p
    exact ((filledRadialCutoffProfile.contDiff : ContDiff ℝ 2 _).contDiffAt).comp p contDiffAt_fst
  exact hχ.mul (contDiffAt_holeExteriorPoissonPolar hR f hp)

end Steklov.Realization.Analytic
