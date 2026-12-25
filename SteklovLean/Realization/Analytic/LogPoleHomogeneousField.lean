module

public import SteklovLean.Realization.Analytic.FilledPeriodizedHomogeneousSeed
public import SteklovLean.Realization.Analytic.LogPoleFilledCorrection
public import SteklovLean.Realization.Analytic.LogPolePeriodizedResidual

@[expose] public section

/-! The actual periodic log seed minus its actual filled correction is
homogeneous on the punctured end to the right of the centre. Boundary-centred
poles cover the entire punctured interior. Trace and uniform estimates remain separate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def logPoleNativeFilledCorrection {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) : (ℝ×ℝ) → ℝ :=
  let z := logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1
  filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2

theorem logPoleNativeFilledCorrection_native {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (ht : filledDoublingA d < t.val) :
    ContDiffAt ℝ 2 (logPoleNativeFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1) (t.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
      (logPoleNativeFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1) (t.val,θ) =
      filledPhysicalPeriodizedForcing t0 θ0
        (logPoleContinuedMetricResidualSource hd0.le hd hα1.le t0 hR hR1) (t,(θ : AddCircle (2*Real.pi))) := by
  let z := logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1
  have hP := (logPoleFilledCorrection_spec hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).1
  have hc := contDiffAt_filledNativeOmegaCorrection hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 (t.val,θ) ht
  have hj := filledNativeOmegaCorrection_native hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2
    (filledPhysicalPeriodizedForcing t0 θ0
      (logPoleContinuedMetricResidualSource hd0.le hd hα1.le t0 hR hR1)) hP (t.val,θ) ht
  have hr : halfLineRetraction (filledDoublingA d) t.val = t :=
    Subtype.ext (halfLineRetraction_eq t.property)
  rw [hr] at hj
  exact ⟨hc,hj⟩

def logPoleHomogeneousField {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (p : ℝ×ℝ) : ℝ :=
  logPolePhysicalPeriodizedSeed t0 θ0 p -
    logPoleNativeFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 p

theorem logPoleHomogeneousField_native {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (ht : filledDoublingA d < t.val) (ht0 : t0.val ≤ t.val)
    (hout : ∀ n : ℤ, R ≤ ‖(⟨filledDoublingScale d t0.val*(t.val-t0.val),
      filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1) (t.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
      (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1) (t.val,θ) = 0 := by
  obtain ⟨hs,hJs⟩ := logPolePhysicalPeriodizedSeed_native_residual hd0.le hd hα1.le
    t0 t θ0 θ hR hR1 ht0 hout
  obtain ⟨hc,hJc⟩ := logPoleNativeFilledCorrection_native hd0 hd hα hα1 hδ hδ1
    t0 t θ0 θ hR hR1 ht
  exact ⟨hs.sub hc,nativeGlobalJacobi_sub_homogeneous hd0.le hd (t.val,θ) hs hc (hJs.trans hJc.symm)⟩

/-- For a boundary centre the right-side condition covers the whole true end. -/
theorem logPoleHomogeneousField_boundaryCentre_native {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (hbase : t0.val = filledDoublingA d) (ht : filledDoublingA d < t.val)
    (hout : ∀ n : ℤ, R ≤ ‖(⟨filledDoublingScale d t0.val*(t.val-t0.val),
      filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1) (t.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
      (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1) (t.val,θ) = 0 :=
  logPoleHomogeneousField_native hd0 hd hα hα1 hδ hδ1 t0 t θ0 θ hR hR1 ht
    (by rw [hbase]; exact t.property) hout

end Steklov.Realization.Analytic
