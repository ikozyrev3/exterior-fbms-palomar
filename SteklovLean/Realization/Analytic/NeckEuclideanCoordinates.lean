module

public import SteklovLean.ImmersionCoordinates
public import SteklovLean.Realization.Analytic.NeckCatenoidSecondFundamental
public import SteklovLean.Realization.Analytic.NeckScaledCatenoidDerivatives

@[expose] public section

/-! Coordinate-preserving transport of the actual neck geometry into the
Euclidean ambient carrier used by the general immersion API. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)
open SteklovLean.CatenoidHarmonicEndData (dot3)

def neckEuclideanCoordinates : (ℝ × ℝ × ℝ) ≃L[ℝ] Ambient3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1,p.2.1,p.2.2]
      invFun := fun p => (p 0,p 1,p 2)
      left_inv := by intro p; rfl
      right_inv := by intro p; ext i; fin_cases i <;> rfl
      map_add' := by intro p q; ext i; fin_cases i <;> rfl
      map_smul' := by intro c p; ext i; fin_cases i <;> rfl }

theorem inner_neckEuclideanCoordinates (u v : ℝ × ℝ × ℝ) :
    ⟪neckEuclideanCoordinates u,neckEuclideanCoordinates v⟫=dot3 u v := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply]
  rfl


def euclideanCatenoid (a : ℝ) (p : ℝ × ℝ) : Ambient3 :=
  neckEuclideanCoordinates (scaledCatenoidImmersion a p.1 p.2)

def euclideanCatenoidNormal (p : ℝ × ℝ) : Ambient3 :=
  neckEuclideanCoordinates (catenoidUnitNormal p.1 p.2)

def euclideanCatenoidRadial (a : ℝ) (p : ℝ × ℝ) : Ambient3 :=
  neckEuclideanCoordinates (a • SteklovLean.CatenoidHarmonicEndData.catTangentσ p.1 p.2)

def euclideanCatenoidAngular (a : ℝ) (p : ℝ × ℝ) : Ambient3 :=
  neckEuclideanCoordinates (a • SteklovLean.CatenoidHarmonicEndData.catTangentθ p.1 p.2)

theorem contDiff_euclideanCatenoid (a : ℝ) : ContDiff ℝ ⊤ (euclideanCatenoid a) := by
  apply neckEuclideanCoordinates.contDiff.comp
  unfold scaledCatenoidImmersion SteklovLean.CatenoidHarmonicEndData.catImmersion
  fun_prop

theorem inner_euclideanCatenoidNormal_self (p : ℝ × ℝ) :
    ⟪euclideanCatenoidNormal p,euclideanCatenoidNormal p⟫=1 :=
  (inner_neckEuclideanCoordinates _ _).trans (catenoidUnitNormal_unit _ _)

theorem inner_euclideanCatenoidNormal_radial (a : ℝ) (p : ℝ × ℝ) :
    ⟪euclideanCatenoidNormal p,euclideanCatenoidRadial a p⟫=0 :=
  (inner_neckEuclideanCoordinates _ _).trans (catenoidUnitNormal_radial_orthogonal _ _ _)

theorem inner_euclideanCatenoidNormal_angular (a : ℝ) (p : ℝ × ℝ) :
    ⟪euclideanCatenoidNormal p,euclideanCatenoidAngular a p⟫=0 :=
  (inner_neckEuclideanCoordinates _ _).trans (catenoidUnitNormal_angular_orthogonal _ _ _)

end Steklov.Realization.Analytic.Neck
