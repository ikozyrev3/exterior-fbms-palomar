module

public import SteklovLean.Realization.Analytic.FilledBoundaryValueNeumann
public import SteklovLean.Realization.Analytic.FilledNativeHalfCutErrorJets
public import SteklovLean.Realization.Analytic.LogPoleCorrectedCutTrace

@[expose] public section

/-! Actual complete C2/alpha value and C1/alpha radial-normal traces of the
SAME corrected logarithmic field. Endpoint Neumann compatibility is proved,
not imposed by projecting the trace. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2722a910_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
theorem logPoleFilledCorrection_robin {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d ≤ 1/2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).1
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).2 θ = 0 :=
  (logPoleFilledCorrection_spec hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).2.1

section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1/2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R < 1)
local notation "Z" => logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
local notation "hB" => logPoleFilledCorrection_robin hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
local notation "hk" => filledDoublingScale_pos hd0.le hd t0.property
local notation "hklo" => le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t0.property)
local notation "E" => filledNativeHalfCutValueErrorJet hd0.le hd hα hα1.le hδ.le hδ1.le Z.1 Z.2 hB hk hklo hR.le hR1.le θ0
local notation "F" => logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le

theorem logPoleHalfValueError_mem_neumann : E ∈ halfNeumannC2Submodule α := by
  let J := filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le Z.1 Z.2
  have hJ := filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le Z.1 Z.2 hB
  exact (halfNeumannC2Submodule α).neg_mem
    (filledBoundaryHalfValue_mem_neumann hk hklo hR.le hR1.le θ0 hα hα1.le J hJ)

def logPoleHalfValueErrorJet : HalfNeumannC2Jet α :=
  ⟨E,logPoleHalfValueError_mem_neumann hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1⟩

def logPoleCorrectedHalfValueJet : HalfNeumannC2Jet α :=
  logPoleHalfValueJet α R + logPoleHalfValueErrorJet hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1


theorem logPoleHalfValueErrorJet_reading (hbase : t0.val = filledDoublingA d) (x : NeckHalfAngle) :
    (logPoleHalfValueErrorJet hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).val.val.1 x =
      -logPoleNativeFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1.le
        (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0)
          (x.val : AddCircle (2*Real.pi)) R) := by
  have he := filledNativeHalfCutValueErrorJet_reading hd0.le hd hα hα1.le hδ.le hδ1.le
    Z.1 Z.2 hB hk hklo hR.le hR1.le θ0 x
  have hb : (filledDoublingA d,θ0) = (t0.val,θ0) := Prod.ext hbase.symm rfl
  exact he.trans (congrArg (fun b => -filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le Z.1 Z.2
    (filledPhysicalRadialCurve (filledDoublingScale d t0.val) b (x.val : AddCircle (2*Real.pi)) R)) hb)

theorem logPoleCorrectedHalfValueJet_reading (hbase : t0.val = filledDoublingA d) (x : NeckHalfAngle) :
    (logPoleCorrectedHalfValueJet hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).val.val.1 x =
      F (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0)
        (x.val : AddCircle (2*Real.pi)) R) := by
  change Real.log R + (logPoleHalfValueErrorJet hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).val.val.1 x = _
  rw [logPoleHalfValueErrorJet_reading hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 hbase x]
  exact (logPoleHomogeneousField_cut_value hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 _).symm


end
end Steklov.Realization.Analytic
