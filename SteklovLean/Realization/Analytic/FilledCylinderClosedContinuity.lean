module

public import SteklovLean.Realization.Analytic.FilledCylinderSource

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Genuine continuity of the full candidate on the closed end and of its
constant radial continuation. This supplies compact-interval weak pairings. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck


theorem continuous_filledCylinderPhysicalSource {a δ : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) :
    Continuous (fun p : ℝ × AddCircle (2*Real.pi) => filledCylinderPhysicalSource δ f p.1 p.2) := by
  unfold filledCylinderPhysicalSource
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
    ((values f).continuous.comp ((((halfLineRetraction a).continuous).comp continuous_fst).prodMk continuous_snd))

end Steklov.Realization.Analytic
