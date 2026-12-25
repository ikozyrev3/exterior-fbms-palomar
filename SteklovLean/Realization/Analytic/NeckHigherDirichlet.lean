module

public import SteklovLean.Realization.Analytic.NeckHigherODE
public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! # Exact homogeneous Dirichlet solutions in higher neck modes
The boundary matrix is genuinely invertible for k≥2 and S>0. The explicit
solution attains both prescribed endpoint values and satisfies the scalar
Jacobi equation. Uniform conormal estimates and angular summation are pending.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem modeGrowing_pos {k : ℝ} (hk : 2 ≤ k) (t : ℝ) : 0 < modeGrowing k t := by
  have ht := Real.tanh_lt_one t
  dsimp [modeGrowing, zeroField]
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem modeGrowingDerivative_pos {k : ℝ} (hk : 2 ≤ k) (t : ℝ) :
    0 < modeGrowingDerivative k t := by
  have hZ : zeroField t ≤ 1 := (le_abs_self _).trans (abs_zeroField_le t)
  have hv : neckPotential t ≤ 1 := (le_abs_self _).trans (abs_neckPotential_le t)
  have hprod : 0 ≤ k * (1 - zeroField t) := mul_nonneg (by linarith) (by linarith)
  have h : 0 < k * (k - zeroField t) - neckPotential t := by nlinarith
  exact mul_pos (Real.exp_pos _) h

theorem strictMono_modeGrowing {k : ℝ} (hk : 2 ≤ k) : StrictMono (modeGrowing k) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_modeGrowing k t).deriv]
    exact modeGrowingDerivative_pos hk t

theorem modeDecaying_reflection (k t : ℝ) : modeDecaying k t = modeGrowing k (-t) := by
  rw [modeDecaying_eq]
  simp [modeGrowing, zeroField, mul_neg]

def modeBoundaryDet (k S : ℝ) : ℝ := modeGrowing k S ^ 2 - modeDecaying k S ^ 2

theorem modeBoundaryDet_pos {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    0 < modeBoundaryDet k S := by
  have hgt : modeDecaying k S < modeGrowing k S := by
    rw [modeDecaying_reflection]
    exact strictMono_modeGrowing hk (by linarith)
  have hp : 0 < modeDecaying k S := by
    rw [modeDecaying_reflection]
    exact modeGrowing_pos hk _
  dsimp [modeBoundaryDet]
  nlinarith

/-- The coefficient of the increasing field. -/
def modeLeftCoefficient (k S a b : ℝ) : ℝ :=
  (b * modeGrowing k S - a * modeDecaying k S) / modeBoundaryDet k S

/-- The coefficient of the decreasing field. -/
def modeRightCoefficient (k S a b : ℝ) : ℝ :=
  (a * modeGrowing k S - b * modeDecaying k S) / modeBoundaryDet k S

def modeDirichlet (k S a b t : ℝ) : ℝ :=
  modeLeftCoefficient k S a b * modeGrowing k t +
    modeRightCoefficient k S a b * modeDecaying k t

theorem modeDirichlet_right {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (a b : ℝ) :
    modeDirichlet k S a b S = b := by
  have hd := (modeBoundaryDet_pos hk hS).ne'
  dsimp [modeDirichlet, modeLeftCoefficient, modeRightCoefficient]
  field_simp
  dsimp [modeBoundaryDet]
  ring

theorem modeDirichlet_left {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (a b : ℝ) :
    modeDirichlet k S a b (-S) = a := by
  have hg : modeGrowing k (-S) = modeDecaying k S := (modeDecaying_reflection k S).symm
  have hd : modeDecaying k (-S) = modeGrowing k S := by
    rw [modeDecaying_reflection, neg_neg]
  have hdet := (modeBoundaryDet_pos hk hS).ne'
  dsimp [modeDirichlet]
  rw [hg, hd]
  dsimp [modeLeftCoefficient, modeRightCoefficient]
  field_simp
  dsimp [modeBoundaryDet]
  ring

def modeDirichletDerivative (k S a b t : ℝ) : ℝ :=
  modeLeftCoefficient k S a b * modeGrowingDerivative k t +
    modeRightCoefficient k S a b * modeDecayingDerivative k t

theorem hasDerivAt_modeDirichlet (k S a b t : ℝ) :
    HasDerivAt (modeDirichlet k S a b) (modeDirichletDerivative k S a b t) t :=
  ((hasDerivAt_modeGrowing k t).const_mul _).add ((hasDerivAt_modeDecaying k t).const_mul _)

theorem hasDerivAt_modeDirichletDerivative (k S a b t : ℝ) :
    HasDerivAt (modeDirichletDerivative k S a b)
      ((k ^ 2 - 2 * neckPotential t) * modeDirichlet k S a b t) t := by
  apply (((hasDerivAt_modeGrowingDerivative k t).const_mul _).add
    ((hasDerivAt_modeDecayingDerivative k t).const_mul _)).congr_deriv
  dsimp [modeDirichlet]
  ring

theorem modeJacobi_dirichlet (k S a b t : ℝ) :
    modeJacobi k (modeDirichlet k S a b) t = 0 := by
  have hd : deriv (modeDirichlet k S a b) = modeDirichletDerivative k S a b :=
    funext fun x => (hasDerivAt_modeDirichlet k S a b x).deriv
  simp only [modeJacobi, hd, (hasDerivAt_modeDirichletDerivative k S a b t).deriv]
  ring

/-- Diagonal entry of the two-end scalar Dirichlet-to-Neumann matrix. -/
def modeDNDiagonal (k S : ℝ) : ℝ :=
  (modeGrowing k S * modeGrowingDerivative k S -
    modeDecaying k S * modeDecayingDerivative k S) / modeBoundaryDet k S

/-- Positive coupling magnitude; the off-diagonal matrix entries are negative. -/
def modeDNCoupling (k S : ℝ) : ℝ := 2 * k * (k ^ 2 - 1) / modeBoundaryDet k S

theorem modeDecayingDerivative_reflection (k t : ℝ) :
    modeDecayingDerivative k t = -modeGrowingDerivative k (-t) := by
  dsimp [modeDecayingDerivative, modeGrowingDerivative, neckPotential, zeroField]
  simp only [Real.tanh_neg, neg_mul, mul_neg, neg_sq]
  ring

theorem modeDN_right {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (a b : ℝ) :
    deriv (modeDirichlet k S a b) S =
      -modeDNCoupling k S * a + modeDNDiagonal k S * b := by
  rw [(hasDerivAt_modeDirichlet k S a b S).deriv]
  have hd := (modeBoundaryDet_pos hk hS).ne'
  have hw := mode_wronskian k S
  dsimp [modeDirichletDerivative, modeLeftCoefficient, modeRightCoefficient,
    modeDNCoupling, modeDNDiagonal]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * a) hw]

theorem modeDN_left {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (a b : ℝ) :
    -deriv (modeDirichlet k S a b) (-S) =
      modeDNDiagonal k S * a - modeDNCoupling k S * b := by
  rw [(hasDerivAt_modeDirichlet k S a b (-S)).deriv]
  have hd : modeDecayingDerivative k (-S) = -modeGrowingDerivative k S := by
    rw [modeDecayingDerivative_reflection, neg_neg]
  have hg : modeGrowingDerivative k (-S) = -modeDecayingDerivative k S := by
    rw [modeDecayingDerivative_reflection, neg_neg]
  have hdet := (modeBoundaryDet_pos hk hS).ne'
  have hw := mode_wronskian k S
  dsimp [modeDirichletDerivative]
  rw [hd, hg]
  dsimp [modeLeftCoefficient, modeRightCoefficient, modeDNCoupling, modeDNDiagonal]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * b) hw]

theorem modeDNCoupling_pos {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    0 < modeDNCoupling k S := by
  apply div_pos _ (modeBoundaryDet_pos hk hS)
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  exact mul_pos (mul_pos (by norm_num) hk0) hk2

end Steklov.Realization.Analytic.Neck
