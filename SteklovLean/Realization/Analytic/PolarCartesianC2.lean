module

public import SteklovLean.Realization.Analytic.PolarCartesianReconstruction
public import SteklovLean.Realization.Analytic.PolarLocalLogCoordinates

@[expose] public section

/-! Local C2 descent of genuine quotient-circle polar scalars to Cartesian
space, including every angle seam, proved through local logarithmic coordinates. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_50cdea5b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem contDiffAt_polarScalarCartesian (F : ℝ → AddCircle (2*Real.pi) → ℝ)
    {r : ℝ} (hr : 0<r) (θ : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 (p.2 : AddCircle (2*Real.pi))) (r,θ)) :
    ContDiffAt ℝ 2 (polarScalarCartesian F) (realPolarPoint r θ) := by
  have hcoord := contDiffAt_polarLocalLogCoordinates hr θ
  have himage : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 (p.2 : AddCircle (2*Real.pi)))
      (polarLocalLogCoordinates r θ (realPolarPoint r θ)) := by
    rw [polarLocalLogCoordinates_base hr θ]
    exact hF
  have hcomp := himage.comp (realPolarPoint r θ) hcoord
  apply hcomp.congr_of_eventuallyEq
  have hbase : Complex.equivRealProdCLM.symm (realPolarPoint r θ)≠0 := by
    rw [complex_encode_realPolarPoint]
    exact polarComplexBase_ne_zero hr θ
  have hnear : {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z≠0}∈nhds (realPolarPoint r θ) :=
    (isOpen_compl_singleton.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds hbase
  filter_upwards [hnear] with z hz
  have hinv := polarLocalLogCoordinates_inverse hr θ z hz
  have hpos : 0<(polarLocalLogCoordinates r θ z).1 := mul_pos hr (Real.exp_pos _)
  calc
    polarScalarCartesian F z=
      polarScalarCartesian F (realPolarPoint (polarLocalLogCoordinates r θ z).1 (polarLocalLogCoordinates r θ z).2) :=
        congrArg (polarScalarCartesian F) hinv.symm
    _ = F (polarLocalLogCoordinates r θ z).1 ((polarLocalLogCoordinates r θ z).2 : AddCircle (2*Real.pi)) :=
      polarScalarCartesian_polar F hpos _

end Steklov.Realization.Analytic
