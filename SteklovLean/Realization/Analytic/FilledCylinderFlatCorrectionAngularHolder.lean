module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrectionBoundary
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonJointHolder

@[expose] public section

/-! Actual joint Holder angular Hessian of the original Robin correction
on the entire closed filled end, pulled back by the exact height shift. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_a7209419_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderZeroShift (a : ℝ) : C(FilledCylinder a,Ici (0 : ℝ) × AddCircle (2*Real.pi)) :=
  ⟨fun p => ((⟨p.1.val-a,by change 0≤p.1.val-a; exact sub_nonneg.mpr p.1.property⟩ : Ici (0 : ℝ)),p.2),
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).subtype_mk _).prodMk continuous_snd⟩

theorem lipschitzWith_filledCylinderZeroShift (a : ℝ) : LipschitzWith 1 (filledCylinderZeroShift a) := by
  apply LipschitzWith.of_dist_le_mul
  intro p z
  simp only [filledCylinderZeroShift,ContinuousMap.coe_mk,Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,
    NNReal.coe_one,one_mul]
  have he : (p.1.val-a)-(z.1.val-a)=p.1.val-z.1.val := by ring
  rw [he]

def filledCylinderFlatCorrectionAngularHessianSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a)
    (halfCylinderPoissonHolderSource hα1
      (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f).val.2.2)


end Steklov.Realization.Analytic
