module

public import SteklovLean.Realization.Analytic.NeckHigherDirichlet

@[expose] public section

/-! # Exact finite-neck decomposition into Poisson tails and genuine corrections -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- Reflection coefficient of the original growing/decaying Jacobi pair. -/
def modeReflectionRatio (k S : ℝ) : ℝ := modeDecaying k S / modeGrowing k S

def modeRightTail (k S t : ℝ) : ℝ := modeGrowing k t / modeGrowing k S

def modeLeftTail (k S t : ℝ) : ℝ := modeDecaying k t / modeGrowing k S

/-- The correction to the genuine right Poisson tail. Its numerator
vanishes at the original right boundary. -/
def modeRightPoissonCorrection (k S t : ℝ) : ℝ :=
  Real.exp (k*(t-S)) * (zeroField S-zeroField t)/(k-zeroField S)

def modeLeftPoissonCorrection (k S t : ℝ) : ℝ :=
  Real.exp (-k*(t+S)) * (zeroField S+zeroField t)/(k-zeroField S)

theorem modeReflectionRatio_pos {k : ℝ} (hk : 2 ≤ k) (S : ℝ) :
    0 < modeReflectionRatio k S := by
  apply div_pos _ (modeGrowing_pos hk S)
  rw [modeDecaying_reflection]
  exact modeGrowing_pos hk _

theorem modeReflectionRatio_lt_one {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    modeReflectionRatio k S < 1 := by
  apply (div_lt_one (modeGrowing_pos hk S)).mpr
  rw [modeDecaying_reflection]
  exact strictMono_modeGrowing hk (by linarith)

theorem modeReflectionRatio_one_sub_sq_pos {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    0 < 1-(modeReflectionRatio k S)^2 := by
  have hp := modeReflectionRatio_pos hk S
  have hl := modeReflectionRatio_lt_one hk hS
  nlinarith

theorem modeRightTail_poisson_decomposition {k : ℝ} (hk : 2 ≤ k) (S t : ℝ) :
    modeRightTail k S t = Real.exp (k*(t-S)) + modeRightPoissonCorrection k S t := by
  have he : Real.exp (k*t) = Real.exp (k*(t-S))*Real.exp (k*S) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : k-zeroField S ≠ 0 := by
    have hZ := abs_zeroField_le S
    have h := le_abs_self (zeroField S)
    linarith
  unfold modeRightTail modeGrowing modeRightPoissonCorrection
  rw [he]
  field_simp
  ring

theorem modeLeftTail_poisson_decomposition {k : ℝ} (hk : 2 ≤ k) (S t : ℝ) :
    modeLeftTail k S t = Real.exp (-k*(t+S)) + modeLeftPoissonCorrection k S t := by
  have he : Real.exp (-(k*t)) = Real.exp (-k*(t+S))*Real.exp (k*S) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : k-zeroField S ≠ 0 := by
    have hZ := abs_zeroField_le S
    have h := le_abs_self (zeroField S)
    linarith
  unfold modeLeftTail modeLeftPoissonCorrection
  rw [modeDecaying_eq]
  unfold modeGrowing
  rw [he]
  field_simp
  ring

@[simp] theorem modeRightPoissonCorrection_right (k S : ℝ) :
    modeRightPoissonCorrection k S S = 0 := by simp [modeRightPoissonCorrection]

@[simp] theorem modeLeftPoissonCorrection_left (k S : ℝ) :
    modeLeftPoissonCorrection k S (-S) = 0 := by simp [modeLeftPoissonCorrection, zeroField]

/-- Exact reflection formula for the original finite Dirichlet solution.
No asymptotic replacement of the finite-neck carrier is made. -/
theorem modeDirichlet_tail_decomposition {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    (a b t : ℝ) :
    modeDirichlet k S a b t =
      ((b-a*modeReflectionRatio k S)*modeRightTail k S t +
        (a-b*modeReflectionRatio k S)*modeLeftTail k S t) /
          (1-(modeReflectionRatio k S)^2) := by
  have hG := (modeGrowing_pos hk S).ne'
  have hD := (modeBoundaryDet_pos hk hS).ne'
  have hR := (modeReflectionRatio_one_sub_sq_pos hk hS).ne'
  unfold modeDirichlet modeLeftCoefficient modeRightCoefficient
    modeReflectionRatio modeRightTail modeLeftTail modeBoundaryDet at *
  field_simp


end Steklov.Realization.Analytic.Neck
