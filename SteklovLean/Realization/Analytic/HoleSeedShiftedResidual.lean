module

public import SteklovLean.Realization.Analytic.HoleGlobalResidualPointValue
public import SteklovLean.Realization.Analytic.HoleResidualConformalNormalization
public import SteklovLean.Realization.Analytic.NativeGlobalJacobiAngularShift

@[expose] public section

/-! Actual shifted Poisson seed terms equal shifted native residual values. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem holeGlobalResidualPointValue_shifted_seed {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0<R)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ) (c : ℝ)
    (hz : R<‖(⟨filledDoublingScale d t0.val*(p.1-t0.val),
      filledDoublingScale d t0.val*(p.2+c-θ0)⟩ : ℂ)‖) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ holeCartesianFixedCutoffValue R f.val.1
        (filledDoublingCentreCoordinates (filledDoublingScale d t0.val) (t0.val,θ0) (q.1,q.2+c))) p=
    holeGlobalResidualPointValue hd0 hd t0 θ0 R f
      ⟨filledDoublingScale d t0.val*(p.1-t0.val),filledDoublingScale d t0.val*(p.2+c-θ0)⟩ := by
  let k := filledDoublingScale d t0.val
  let base := (t0.val,θ0)
  let z : ℂ := ⟨k*(p.1-t0.val),k*(p.2+c-θ0)⟩
  let U := fun q ↦ holeCartesianFixedCutoffValue R f.val.1 (filledDoublingCentreCoordinates k base q)
  have hk : k≠0 := (filledDoublingScale_pos hd0 hd t0.property).ne'
  have hcover : filledDoublingCentreCover k base (Complex.equivRealProdCLM z)=(p.1,p.2+c) := by
    apply Prod.ext
    · change t0.val+(k*(p.1-t0.val))/k=p.1
      rw [mul_div_cancel_left₀ _ hk]
      ring
    · change θ0+(k*(p.2+c-θ0))/k=p.2+c
      rw [mul_div_cancel_left₀ _ hk]
      ring
  have hcut := contDiffAt_holeCartesianFixedCutoffValue_complex hR f z hz
  have hreg : ContDiffAt ℝ 2 U (p.1,p.2+c) := by
    have he : filledDoublingCentreCoordinates k base (p.1,p.2+c)=Complex.equivRealProdCLM z := rfl
    rw [← he] at hcut
    exact hcut.comp _ (contDiff_filledDoublingCentreCoordinates k base).contDiffAt
  have hs := filledDoublingNativeGlobalConjugatedJacobi_angular_shift hd0 hd U p c hreg
  change filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun q ↦ U (q.1,q.2+c)) p=
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd U
      (filledDoublingCentreCover k base (Complex.equivRealProdCLM z))
  rw [hcover]
  exact hs

end Steklov.Realization.Analytic
