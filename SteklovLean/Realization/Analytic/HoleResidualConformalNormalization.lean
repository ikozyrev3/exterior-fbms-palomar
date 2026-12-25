module

public import SteklovLean.Realization.Analytic.FilledDoublingCentreGlobalOperator
public import SteklovLean.Realization.Analytic.FilledDoublingCentreInverseMetric
public import SteklovLean.Realization.Analytic.HolePoissonCartesianC2

@[expose] public section

/-! Exact distinction between the physical flat residual P v and the
already metric-normalized native residual hat-lambda^-2 P v. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledDoublingNativeGlobalPhysicalOperator_unscale {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : ℝ) (θ0 : ℝ)
    (u : (ℝ×ℝ)→ℝ) (z : ℝ×ℝ) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun p ↦ u (filledDoublingCentreCoordinates (filledDoublingScale d t0) (t0,θ0) p))
      (filledDoublingCentreCover (filledDoublingScale d t0) (t0,θ0) z)=
    filledDoublingCentreInverseMetricProfile d t0
      (filledDoublingCentreCover (filledDoublingScale d t0) (t0,θ0) z).1*
      filledDoublingCentreNativeGlobalPhysicalOperator (k := filledDoublingScale d t0)
        hd0 hd (t0,θ0) u z := by
  unfold filledDoublingCentreInverseMetricProfile filledDoublingCentreNativeGlobalPhysicalOperator
  dsimp only
  have hk := (filledDoublingScale_pos_all hd0 hd t0).ne'
  have hp := (filledDoublingScale_pos_all hd0 hd
    (filledDoublingCentreCover (filledDoublingScale d t0) (t0,θ0) z).1).ne'
  field_simp
  <;> ring


theorem contDiffAt_holeCartesianFixedCutoffValue_complex {R : ℝ} (hR : 0<R)
    {α : ℝ≥0} (f : CircleC2Jet α) (z : ℂ) (hz : R<‖z‖) :
    ContDiffAt ℝ 2 (holeCartesianFixedCutoffValue R f.val.1) (Complex.equivRealProdCLM z) := by
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z := by
    apply Prod.ext
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  rw [← he]
  exact contDiffAt_holeCartesianFixedCutoffValue hR hz f z.arg


end Steklov.Realization.Analytic
