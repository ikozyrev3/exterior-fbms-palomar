module

public import SteklovLean.Realization.Analytic.FilledModeRadial

@[expose] public section

/-! Construct the actual higher-mode left Robin field, including its exact
Wronskian with the normalized decaying field. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledModeGrowing (k a t : ℝ) : ℝ := Real.exp (-k*a)*modeGrowing k t

def filledModeGrowingDerivative (k a t : ℝ) : ℝ := Real.exp (-k*a)*modeGrowingDerivative k t

theorem hasDerivAt_filledModeGrowing (k a t : ℝ) :
    HasDerivAt (filledModeGrowing k a) (filledModeGrowingDerivative k a t) t :=
  (hasDerivAt_modeGrowing k t).const_mul (Real.exp (-k*a))

theorem hasDerivAt_filledModeGrowingDerivative (k a t : ℝ) :
    HasDerivAt (filledModeGrowingDerivative k a)
      ((k^2-2*neckPotential t)*filledModeGrowing k a t) t := by
  apply ((hasDerivAt_modeGrowingDerivative k t).const_mul (Real.exp (-k*a))).congr_deriv
  unfold filledModeGrowing
  ring

theorem filledModeGrowing_robin {c d a : ℝ} (hw : zeroField a=c)
    (hd : d=1-2*c^2) (k : ℝ) :
    filledModeGrowingDerivative k a a-c*filledModeGrowing k a a=k^2-2*c*k-d := by
  unfold filledModeGrowingDerivative filledModeGrowing modeGrowingDerivative modeGrowing
  have he : Real.exp (-k*a)*Real.exp (k*a)=1 := by
    rw [← Real.exp_add,show -k*a+k*a=0 by ring,Real.exp_zero]
  have hp : neckPotential a=1-c^2 := by unfold neckPotential; rw [hw]
  rw [hw,hp,hd]
  nlinarith only [congrArg (fun z : ℝ => z*(k*(k-c)-(1-c^2))) he,
    congrArg (fun z : ℝ => z*(c*(k-c))) he]

def filledModeRobin (k c d a t : ℝ) : ℝ :=
  filledModeGrowing k a t+filledModeReflection k c d*filledModeDecaying k a t

def filledModeRobinDerivative (k c d a t : ℝ) : ℝ :=
  filledModeGrowingDerivative k a t+filledModeReflection k c d*filledModeDecayingDerivative k a t

theorem hasDerivAt_filledModeRobin (k c d a t : ℝ) :
    HasDerivAt (filledModeRobin k c d a) (filledModeRobinDerivative k c d a t) t :=
  (hasDerivAt_filledModeGrowing k a t).add
    ((hasDerivAt_filledModeDecaying k a t).const_mul (filledModeReflection k c d))

theorem hasDerivAt_filledModeRobinDerivative (k c d a t : ℝ) :
    HasDerivAt (filledModeRobinDerivative k c d a)
      ((k^2-2*neckPotential t)*filledModeRobin k c d a t) t := by
  apply ((hasDerivAt_filledModeGrowingDerivative k a t).add
    ((hasDerivAt_filledModeDecayingDerivative k a t).const_mul (filledModeReflection k c d))).congr_deriv
  unfold filledModeRobin
  ring

theorem filledModeRobin_robin {k c d a : ℝ} (hk : 1≤k) (hc : 1/2≤c) (hd : d≤1/2)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) :
    filledModeRobinDerivative k c d a a-c*filledModeRobin k c d a a=0 := by
  have hg := filledModeGrowing_robin hw hcritical k
  have hy := filledModeDecaying_robin hw hcritical k
  rw [(hasDerivAt_filledModeDecaying k a a).deriv] at hy
  have hp := (filledModeDenominator_pos hk hc hd).ne'
  unfold filledModeRobinDerivative filledModeRobin
  calc
    _ = (filledModeGrowingDerivative k a a-c*filledModeGrowing k a a)+
      filledModeReflection k c d*(filledModeDecayingDerivative k a a-c*filledModeDecaying k a a) := by ring
    _ = 0 := by rw [hg,hy]; unfold filledModeReflection; field_simp; ring

theorem filledModeRobin_wronskian (k c d a t : ℝ) :
    filledModeRobinDerivative k c d a t*filledModeDecaying k a t-
      filledModeRobin k c d a t*filledModeDecayingDerivative k a t=2*k*(k^2-1) := by
  have he : Real.exp (-k*a)*Real.exp (k*a)=1 := by
    rw [← Real.exp_add,show -k*a+k*a=0 by ring,Real.exp_zero]
  calc
    _ = (Real.exp (-k*a)*Real.exp (k*a))*(modeGrowingDerivative k t*modeDecaying k t-
      modeGrowing k t*modeDecayingDerivative k t) := by
      unfold filledModeRobinDerivative filledModeRobin filledModeGrowingDerivative filledModeGrowing
        filledModeDecayingDerivative filledModeDecaying
      ring
    _ = _ := by rw [he,one_mul,mode_wronskian]

end Steklov.Realization.Analytic
