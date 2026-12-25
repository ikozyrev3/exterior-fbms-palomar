module

public import SteklovLean.Realization.Finite.BoundaryKernelAngularIntegral
public import SteklovLean.Realization.Finite.IndependentDoublingResiduals
public import SteklovLean.Realization.Finite.RegularPolygonDoublingData

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Literal full height in Proposition prop:limit. The factor b times the
mean boundary weight is written as its identical original finite sum. -/
def limitingDoublingFullHeight (y : FiniteDoublingCoordinates I J) (i : I) : ℝ :=
  doublingVarsigma y * doublingFullWeight y i +
  2 * realizationCriticalParameter 0 * doublingBackground y +
  (∑ j, doublingBoundaryWeight y j) / 2

/-- Literal boundary height in Proposition prop:limit. -/
def limitingDoublingBoundaryHeight (y : FiniteDoublingCoordinates I J) (j : J) : ℝ :=
  doublingVarsigma y * doublingBoundaryWeight y j + doublingBackground y +
  realizationCriticalParameter 0 * (∑ k, doublingBoundaryWeight y k) / 2

/-- Literal complex full force F_t - i F_theta in Proposition prop:limit. -/
def limitingDoublingFullForce [DecidableEq I]
    (y : FiniteDoublingCoordinates I J) (i : I) : ℂ :=
  (-(doublingBackground y : ℂ) + ∑ k ∈ Finset.univ.erase i,
    (doublingFullWeight y k : ℂ) * doublingComplexPoint y i /
      (doublingComplexPoint y i - doublingComplexPoint y k)) /
    (doublingFullWeight y i : ℂ)

/-- Literal boundary force, using the derivative of the ORIGINAL K_* function. -/
def limitingDoublingBoundaryForce [DecidableEq J]
    (y : FiniteDoublingCoordinates I J) (j : J) : ℝ :=
  (∑ k ∈ Finset.univ.erase j, doublingBoundaryWeight y k *
    deriv boundaryStarKernel (doublingBoundaryAngle y j - doublingBoundaryAngle y k)) /
    doublingBoundaryWeight y j

/-- Both source limiting height families vanish at the EXACT regular-polygon
point, for all positive counts; no force or inverse assertion is assumed. -/
theorem regularPolygon_limiting_heights_zero (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    (∀ i, limitingDoublingFullHeight (regularPolygonDoublingCoordinates gamma b) i = 0) ∧
    (∀ j, limitingDoublingBoundaryHeight (regularPolygonDoublingCoordinates gamma b) j = 0) := by
  have hc : realizationCriticalParameter 0 ^ 2 = (1 : ℝ)/2 := by
    unfold realizationCriticalParameter
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1-0)/2)]
    norm_num
  constructor
  · intro i
    simp only [limitingDoublingFullHeight, regularPolygonDoublingCoordinates,
      doublingVarsigma, doublingFullWeight, doublingBackground, doublingBoundaryWeight,
      doublingSourceGamma, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  · intro j
    simp only [limitingDoublingBoundaryHeight, regularPolygonDoublingCoordinates,
      doublingVarsigma, doublingBackground, doublingBoundaryWeight,
      doublingSourceGamma, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    nlinarith [hc]


/-- The exact proposed M_0 in the SAME independent output space as M_d.
This definition does not assert convergence or invertibility. The minus
sign in the angular component comes from F_t - i F_theta in the source. -/
def limitingDoublingResidualMap (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) :
    IndependentDoublingResiduals gamma b :=
  ((fun i => limitingDoublingFullHeight y i.1),
   (fun j => limitingDoublingBoundaryHeight y j.1),
   (fun i => (limitingDoublingFullForce y i.1).re),
   (fun i => -(limitingDoublingFullForce y i.1).im),
   (fun j => limitingDoublingBoundaryForce y j.1))

end SteklovLean.Realization.Finite


