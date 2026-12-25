module

public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.NeckGlobalSourceExtension

@[expose] public section

/-! Norm-controlled whole-cylinder extension by the actual nonexpanding
closed-end retraction. This extends source values, not a geometric surface. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck

def filledCylinderRetraction (a : ℝ) : C(GlobalAngularCylinder,FilledCylinder a) :=
  ⟨fun p => (halfLineRetraction a p.1,p.2),
    (((halfLineRetraction a).continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem filledCylinderRetraction_lipschitz (a : ℝ) : LipschitzWith 1 (filledCylinderRetraction a) := by
  apply LipschitzWith.of_dist_le_mul
  intro p z
  have hr := ((LipschitzWith.const a).max LipschitzWith.id).dist_le_mul p.1 z.1
  simp only [max_eq_right (show (0 : ℝ≥0)≤1 by norm_num),NNReal.coe_one,one_mul] at hr
  change max (dist (max a p.1) (max a z.1)) (dist p.2 z.2)≤(1 : ℝ)*max (dist p.1 z.1) (dist p.2 z.2)
  rw [one_mul]
  exact max_le (hr.trans (le_max_left _ _)) (le_max_right _ _)

def filledCylinderGlobalExtensionCLM (a : ℝ) (α : ℝ≥0) :
    FilledCylinderSource a α →L[ℝ] Source GlobalAngularCylinder α :=
  nonexpandingSourcePullbackCLM α (filledCylinderRetraction a) (filledCylinderRetraction_lipschitz a)

theorem filledCylinderGlobalExtensionCLM_values {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (p : GlobalAngularCylinder) :
    values (filledCylinderGlobalExtensionCLM a α f) p=values f (halfLineRetraction a p.1,p.2) := rfl

theorem norm_filledCylinderGlobalExtensionCLM_apply_le {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) : ‖filledCylinderGlobalExtensionCLM a α f‖≤‖f‖ :=
  norm_nonexpandingSourcePullback_le _ (filledCylinderRetraction_lipschitz a) f


theorem filledCylinderGlobalExtensionCLM_on_end {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderGlobalExtensionCLM a α f) (p.1.val,p.2)=values f p := by
  rw [filledCylinderGlobalExtensionCLM_values]
  have hp : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  rw [hp]

end Steklov.Realization.Analytic
