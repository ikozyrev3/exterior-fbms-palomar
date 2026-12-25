module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import SteklovLean.MazetMendesProfiles

@[expose] public section

noncomputable section
open scoped ContDiff
namespace SteklovLean.MazetMendesParametrization
open MazetMendesProfiles
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

def coordinates (α t θ : ℝ) : Fin 3 → ℝ :=
  ![radius α t * Real.cos θ, radius α t * Real.sin θ, height α t]
def timeCoordinates (α t θ : ℝ) : Fin 3 → ℝ :=
  ![radialVelocity α t * Real.cos θ, radialVelocity α t * Real.sin θ, scale α]
def angleCoordinates (α t θ : ℝ) : Fin 3 → ℝ :=
  ![-radius α t * Real.sin θ, radius α t * Real.cos θ, 0]
def position (α t θ : ℝ) : Ambient := WithLp.toLp 2 (coordinates α t θ)
def timeVector (α t θ : ℝ) : Ambient := WithLp.toLp 2 (timeCoordinates α t θ)
def angleVector (α t θ : ℝ) : Ambient := WithLp.toLp 2 (angleCoordinates α t θ)

theorem time_derivative (α t θ : ℝ) :
    HasDerivAt (fun u ↦ position α u θ) (timeVector α t θ) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (radius_derivative α t).mul_const _
  · exact (radius_derivative α t).mul_const _
  · exact height_derivative α t

theorem angle_derivative (α t θ : ℝ) :
    HasDerivAt (fun u ↦ position α t u) (angleVector α t θ) θ := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (Real.hasDerivAt_cos θ).const_mul (radius α t) using 1 <;> first | rfl | simp [angleCoordinates]
  · exact (Real.hasDerivAt_sin θ).const_mul _
  · exact hasDerivAt_const θ _

theorem orthogonal (α t θ : ℝ) : inner ℝ (timeVector α t θ) (angleVector α t θ) = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,timeVector,angleVector,timeCoordinates,
    angleCoordinates,dotProduct,Fin.sum_univ_three]
  ring

theorem time_metric (α t θ : ℝ) : inner ℝ (timeVector α t θ) (timeVector α t θ) = radius α t ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : Fin 3, timeCoordinates α t θ i * timeCoordinates α t θ i) = _
  simp only [Fin.sum_univ_three]
  dsimp [timeCoordinates]
  nlinarith [conformal_identity α t,
    congrArg (fun x : ℝ ↦ radialVelocity α t ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]

theorem angle_metric (α t θ : ℝ) : inner ℝ (angleVector α t θ) (angleVector α t θ) = radius α t ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : Fin 3, angleCoordinates α t θ i * angleCoordinates α t θ i) = _
  simp only [Fin.sum_univ_three]
  dsimp [angleCoordinates]
  nlinarith [congrArg (fun x : ℝ ↦ radius α t ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]

theorem boundary_velocity (α θ : ℝ) : timeVector α 0 θ = Real.cos α • position α 0 θ := by
  ext i
  fin_cases i <;> simp [timeVector,position,timeCoordinates,coordinates,
    boundary_radial_velocity,boundary_height_velocity,mul_assoc]

theorem boundary_norm_sq (α θ : ℝ) : inner ℝ (position α 0 θ) (position α 0 θ) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : Fin 3, coordinates α 0 θ i * coordinates α 0 θ i) = _
  simp only [Fin.sum_univ_three]
  dsimp [coordinates]
  nlinarith [boundary_sphere α,
    congrArg (fun x : ℝ ↦ radius α 0 ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]

/-- The parametrization has nonzero conformal factor on the entire half-cylinder. -/
theorem radius_pos {α t : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi/2) (ht : 0 ≤ t) :
    0 < radius α t := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hα1⟩
  have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
  unfold radius
  exact mul_pos hc (add_pos_of_pos_of_nonneg (Real.cosh_pos t) (mul_nonneg hc.le hs))

/-- The unit meridional vector pointing out of the half-cylinder is minus
its position on the sphere, exactly the exterior free-boundary condition. -/
theorem boundary_outward_vector {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi/2) (θ : ℝ) :
    (- (Real.cos α)⁻¹) • timeVector α 0 θ = -position α 0 θ := by
  have hc : Real.cos α ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hα1⟩)
  rw [boundary_velocity,smul_smul]
  simp [hc]

end SteklovLean.MazetMendesParametrization


