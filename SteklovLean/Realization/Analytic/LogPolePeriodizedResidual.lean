module

public import SteklovLean.Realization.Analytic.FilledPhysicalPeriodizedForcing
public import SteklovLean.Realization.Analytic.LogPoleMetricExteriorReading
public import SteklovLean.Realization.Analytic.LogPoleShiftedResidual

@[expose] public section

/-! Actual periodized logarithmic seed and exact native residual on the
closed exterior to every pole image, on the right side of its centre. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def logPolePhysicalPeriodizedSeed {d : ℝ} (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (p : ℝ×ℝ) : ℝ :=
  physicalCentrePeriodization (filledDoublingScale d t0.val) (t0.val,θ0) logPoleComplexSeed p

theorem logPolePhysicalPeriodizedSeed_native_residual {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) (hα1 : (α : ℝ) ≤ 1)
    (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (ht : t0.val ≤ t.val)
    (hout : ∀ n : ℤ, R ≤ ‖(⟨filledDoublingScale d t0.val*(t.val-t0.val),
      filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (logPolePhysicalPeriodizedSeed t0 θ0) (t.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (logPolePhysicalPeriodizedSeed t0 θ0) (t.val,θ) =
      filledPhysicalPeriodizedForcing t0 θ0
        (logPoleContinuedMetricResidualSource hd0 hd hα1 t0 hR hR1) (t,(θ : AddCircle (2*Real.pi))) := by
  let k := filledDoublingScale d t0.val
  let base := (t0.val,θ0)
  let p := (t.val,θ)
  let L := 2*Real.pi*k
  let q := logPoleContinuedMetricResidualSource hd0 hd hα1 t0 hR hR1
  let φ : C(ℝ×ℝ,ℂ) :=
    ⟨fun x => Complex.equivRealProdCLM.symm (filledDoublingCentreCoordinates k base x),
      Complex.equivRealProdCLM.symm.continuous.comp (contDiff_filledDoublingCentreCoordinates k base).continuous⟩
  have hk : 0 < k := filledDoublingScale_pos hd0 hd t0.property
  have hφ : ContDiff ℝ 2 φ := Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_filledDoublingCentreCoordinates k base)
  have hL : 0 < L := mul_pos (mul_pos (by norm_num) Real.pi_pos) hk
  have hzero (n : ℤ) : φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I ≠ 0 :=
    norm_pos_iff.mp (hR.trans_le (hout n))
  obtain ⟨hc,hs,hJ⟩ := logPoleComplexSeed_periodization_native hd0 hd hL φ hφ p hzero
  have hterm (n : ℤ) : filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun x => logPoleComplexSeed (φ x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p =
      values q (φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) := by
    let c := (n : ℝ)*(2*Real.pi)
    let z := φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I
    have hz : z = (⟨k*(p.1-t0.val),k*(p.2+c-θ0)⟩ : ℂ) := by
      apply Complex.ext <;> change _ = _ <;> simp [z,φ,filledDoublingCentreCoordinates,L,c,base] <;> ring
    have he : (fun x => logPoleComplexSeed (φ x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) =
        (fun x => logPoleCartesianSeed (filledDoublingCentreCoordinates k base (x.1,x.2+c))) := by
      funext x
      apply congrArg logPoleCartesianSeed
      apply Prod.ext <;> change _ = _ <;> simp [φ,filledDoublingCentreCoordinates,L,c,base] <;> ring
    have hhalf : 0 ≤ z.re := by
      rw [hz]
      exact mul_nonneg hk.le (sub_nonneg.mpr ht)
    have hq := logPoleContinuedMetricResidualSource_exterior hd0 hd hα1 t0 θ0 hR hR1
      (⟨z,hhalf,hout n⟩ : halfClosedExterior R)
    change values q z = logPoleNativeMetricResidual hd0 hd t0 θ0 (Complex.equivRealProdCLM z) at hq
    rw [hz] at hq
    rw [he]
    exact (logPoleNativeMetricResidual_shifted_seed hd0 hd t0 θ0 p c
      (by rw [← hz]; exact hzero n)).trans
      (hq.symm.trans (congrArg (values q) hz.symm))
  refine ⟨hc,hJ.trans ?_⟩
  rw [filledPhysicalPeriodizedForcing_real]
  exact tsum_congr hterm

end Steklov.Realization.Analytic
