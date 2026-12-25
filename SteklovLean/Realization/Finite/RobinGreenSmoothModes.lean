module

public import SteklovLean.Realization.Finite.AnnulusRadialGeometry
public import SteklovLean.Realization.Finite.RobinGreenFirstMode

@[expose] public section

/-! Actual smoothness of the explicit mode functions, needed for weak
Green identities. The kernels themselves have a derivative jump at the pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace SteklovLean.Realization.Finite

@[fun_prop] theorem radialSech_contDiff : ContDiff ℝ ∞ radialSech := by
  exact contDiff_const.div Real.contDiff_cosh (fun t => (Real.cosh_pos t).ne')

@[fun_prop] theorem jacobiExponentialMode_contDiff (a T : ℝ) :
    ContDiff ℝ ∞ (jacobiExponentialMode a T) := by
  unfold jacobiExponentialMode
  fun_prop

@[fun_prop] theorem greenDecayingMode_contDiff (c : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (greenDecayingMode c n) := by
  exact (jacobiExponentialMode_contDiff (-(n : ℝ)) (Real.artanh c)).neg

@[fun_prop] theorem greenRobinSolution_contDiff (c : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (greenRobinSolution c n) := by
  unfold greenRobinSolution
  fun_prop

@[fun_prop] theorem firstModeGrowing_contDiff (T : ℝ) : ContDiff ℝ ∞ (firstModeGrowing T) := by
  unfold firstModeGrowing
  fun_prop

@[fun_prop] theorem greenFirstRobin_contDiff (c : ℝ) : ContDiff ℝ ∞ (greenFirstRobin c) := by
  unfold greenFirstRobin
  fun_prop

end SteklovLean.Realization.Finite


