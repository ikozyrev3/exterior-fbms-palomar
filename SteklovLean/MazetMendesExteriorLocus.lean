module

public import SteklovLean.MazetMendesBoundaryGeometry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold RealInnerProductSpace
namespace SteklovLean.MazetMendesExteriorLocus
open MazetMendesProfiles MazetMendesParametrization MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)

theorem radialVelocity_pos {α t : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (ht : 0 ≤ t) : 0 < radialVelocity α t := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hα1⟩
  exact mul_pos hc (add_pos_of_nonneg_of_pos (Real.sinh_nonneg_iff.mpr ht)
    (mul_pos hc (Real.cosh_pos t)))

theorem radius_strictMonoOn {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    StrictMonoOn (radius α) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((continuous_iff_continuousAt.mpr (fun t ↦ (radius_derivative α t).continuousAt)).continuousOn)
  intro t ht
  rw [(radius_derivative α t).deriv]
  exact radialVelocity_pos hα hα1 (interior_subset ht)

theorem height_nonneg {α t : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (ht : 0 ≤ t) : 0 ≤ height α t := by
  have hc : 0 ≤ Real.cos α := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hα1⟩).le
  exact mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hα, by linarith [Real.pi_pos]⟩)
    (by positivity)

theorem height_monotone {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    Monotone (height α) := by
  have hc : 0 ≤ Real.cos α := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hα1⟩).le
  have hs := Real.sin_nonneg_of_mem_Icc ⟨hα, show α ≤ Real.pi by linarith [Real.pi_pos]⟩
  intro x y hxy
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hxy hc) 1) hs

theorem position_norm_sq (α t θ : ℝ) :
    ‖position α t θ‖ ^ 2 = radius α t ^ 2 + height α t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : Fin 3, coordinates α t θ i * coordinates α t θ i) = _
  simp only [Fin.sum_univ_three]
  dsimp [coordinates]
  nlinarith [congrArg (fun z : ℝ ↦ radius α t ^ 2 * z) (Real.sin_sq_add_cos_sq θ)]

theorem position_exterior {α t : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (ht : 0 ≤ t) (θ : ℝ) : 1 ≤ ‖position α t θ‖ := by
  have hr := (radius_strictMonoOn hα hα1).monotoneOn (show 0 ∈ Ici (0:ℝ) from by simp) ht ht
  have hz := height_monotone hα hα1 ht
  have hr0 := (radius_pos hα hα1 (le_refl 0)).le
  have hz0 := height_nonneg hα hα1 (le_refl 0)
  have hbound := boundary_sphere α
  have hn := position_norm_sq α t θ
  have : radius α 0 ^ 2 ≤ radius α t ^ 2 := sq_le_sq₀ hr0 (le_trans hr0 hr) |>.mpr hr
  have : height α 0 ^ 2 ≤ height α t ^ 2 := sq_le_sq₀ hz0 (le_trans hz0 hz) |>.mpr hz
  nlinarith [norm_nonneg (position α t θ)]

theorem position_sphere_iff {α t : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (ht : 0 ≤ t) (θ : ℝ) : ‖position α t θ‖ = 1 ↔ t = 0 := by
  constructor
  · intro he
    by_contra hne
    have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    have hr := radius_strictMonoOn hα hα1 (show 0 ∈ Ici (0:ℝ) from by simp) ht hpos
    have hz := height_monotone hα hα1 ht
    have hr0 := radius_pos hα hα1 (le_refl 0)
    have hz0 := height_nonneg hα hα1 (le_refl 0)
    have hrr : radius α 0 ^ 2 < radius α t ^ 2 := sq_lt_sq₀ hr0.le (le_trans hr0.le hr.le) |>.mpr hr
    have hzz : height α 0 ^ 2 ≤ height α t ^ 2 := sq_le_sq₀ hz0 (le_trans hz0 hz) |>.mpr hz
    have hn := position_norm_sq α t θ
    rw [he] at hn
    nlinarith [boundary_sphere α]
  · rintro rfl
    have hn := position_norm_sq α 0 θ
    rw [boundary_sphere] at hn
    nlinarith [norm_nonneg (position α 0 θ)]

theorem exterior {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (q : HalfCylinder 0) : 1 ≤ ‖exteriorPosition α q‖ := by
  rw [MazetMendesBoundaryGeometry.position_extChartCentre]
  exact position_exterior hα hα1 q.1.property _

theorem sphere_preimage_iff_boundary {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (q : HalfCylinder 0) : ‖exteriorPosition α q‖ = 1 ↔
      q ∈ (𝓡∂ 2).boundary (HalfCylinder 0) := by
  rw [MazetMendesBoundaryGeometry.position_extChartCentre,
    position_sphere_iff hα hα1 q.1.property]
  exact (FraserSargentHalfCylinderCharts.isBoundaryPoint_iff 0 q).symm

end SteklovLean.MazetMendesExteriorLocus


