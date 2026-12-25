module

public import SteklovLean.MazetMendesParametrization

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.MazetMendesSecondDerivatives
end SteklovLean.MazetMendesSecondDerivatives

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace SteklovLean.MazetMendesUnitNormal
open MazetMendesProfiles MazetMendesParametrization MazetMendesSecondDerivatives

/-- Upward normal determined by the actual two tangent vectors. -/
def normal (α t θ : ℝ) : Ambient := WithLp.toLp 2
  ![-scale α / radius α t * Real.cos θ,
    -scale α / radius α t * Real.sin θ, radialVelocity α t / radius α t]

theorem inner_time (α t θ : ℝ) : inner ℝ (normal α t θ) (timeVector α t θ) = 0 := by
  by_cases hr : radius α t = 0
  · simp [normal,hr,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  dsimp [normal,timeVector,timeCoordinates]
  have ht := Real.sin_sq_add_cos_sq θ
  simp only [starRingEnd_apply, star_trivial]
  field_simp
  nlinarith [congrArg (fun x : ℝ => scale α * radialVelocity α t * x) ht]

theorem inner_angle (α t θ : ℝ) : inner ℝ (normal α t θ) (angleVector α t θ) = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    normal,angleVector,angleCoordinates]
  ring

theorem inner_self (α t θ : ℝ) (hr : radius α t ≠ 0) : inner ℝ (normal α t θ) (normal α t θ) = 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  dsimp [normal]
  simp only [starRingEnd_apply, star_trivial]
  field_simp
  nlinarith [conformal_identity α t,
    congrArg (fun x : ℝ => scale α ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]


end SteklovLean.MazetMendesUnitNormal


