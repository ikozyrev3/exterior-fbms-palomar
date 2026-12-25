module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import SteklovLean.Realization.Analytic.FilledPoissonCompatibleJet
public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback

@[expose] public section

/-! Joint Holder control on the CLOSED normalized physical annulus,
including both radial boundary and half-cut endpoint angles. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_9a7b4f30_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev HoleClosedRadialInterval := Icc (1 : ℝ) 2
abbrev HoleClosedPolarAnnulus := HoleClosedRadialInterval × AddCircle (2*Real.pi)

theorem log_closed_radial_lipschitz (x y : HoleClosedRadialInterval) :
    |Real.log x.val-Real.log y.val|≤|x.val-y.val| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.log)
    (fun z (hz : z∈Icc (1 : ℝ) 2) => Real.differentiableAt_log (by linarith [hz.1] : z≠0))
    (fun z (hz : z∈Icc (1 : ℝ) 2) => by
      rw [Real.deriv_log,Real.norm_eq_abs,abs_inv,abs_of_pos (by linarith [hz.1] : 0<z)]
      exact inv_le_one_of_one_le₀ hz.1)
    (convex_Icc (1 : ℝ) 2) y.property x.property
  simpa only [Real.norm_eq_abs,one_mul] using h

def holeClosedLogMap : C(HoleClosedPolarAnnulus,FilledCylinder 0) :=
  ⟨fun p => (⟨Real.log p.1.val,Real.log_nonneg p.1.property.1⟩,p.2),by
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    exact Continuous.log (continuous_subtype_val.comp continuous_fst)
      (fun p => by linarith [p.1.property.1])⟩

theorem holeClosedLogMap_lipschitz : LipschitzWith 1 holeClosedLogMap := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change max |Real.log p.1.val-Real.log q.1.val| (dist p.2 q.2)≤
    (1 : ℝ)*max |p.1.val-q.1.val| (dist p.2 q.2)
  rw [one_mul]
  exact max_le_max (log_closed_radial_lipschitz p.1 q.1) le_rfl

def holeClosedPoissonCoordinateSource {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (i : Fin 6) : Source HoleClosedPolarAnnulus α :=
  nonexpandingSourcePullback holeClosedLogMap holeClosedLogMap_lipschitz
    ((filledPoissonCompatibleJet hα hα1 f).val i)


theorem norm_holeClosedPoissonCoordinateSource_le {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 6) :
    ‖holeClosedPoissonCoordinateSource hα hα1 f i‖≤poissonC2HolderConstant α*‖f‖ :=
  (norm_nonexpandingSourcePullback_le holeClosedLogMap holeClosedLogMap_lipschitz _).trans
    ((norm_filledC2HolderJet_coordinate_le _ i).trans (norm_filledPoissonCompatibleJet_le hα hα1 f))

end Steklov.Realization.Analytic
