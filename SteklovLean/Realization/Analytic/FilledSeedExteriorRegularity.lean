module

public import SteklovLean.Realization.Analytic.FilledPeriodizedSeedResidual

@[expose] public section

/-! Genuine C2 regularity at every observation outside ALL translated
source holes, including observations on the original straight boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalPeriodizedSeed_contDiffAt_exterior {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hR : 0<R)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α) (p : ℝ×ℝ)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t0.val*(p.1-t0.val),
      filledDoublingScale d t0.val*(p.2-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (filledPhysicalPeriodizedSeed t0 θ0 R f) p := by
  let k := filledDoublingScale d t0.val
  let φ : C(ℝ×ℝ,ℂ) :=
    ⟨fun x => Complex.equivRealProdCLM.symm (filledDoublingCentreCoordinates k (t0.val,θ0) x),
      Complex.equivRealProdCLM.symm.continuous.comp
        (contDiff_filledDoublingCentreCoordinates k (t0.val,θ0)).continuous⟩
  have hφ : ContDiff ℝ 2 φ := Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_filledDoublingCentreCoordinates k (t0.val,θ0))
  exact (holeCartesianFixedCutoff_periodized_native hd0 hd
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (filledDoublingScale_pos hd0 hd t0.property))
    hR f φ hφ p hout).1


end Steklov.Realization.Analytic
