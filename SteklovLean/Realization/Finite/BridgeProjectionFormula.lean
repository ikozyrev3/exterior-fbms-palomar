module

public import SteklovLean.Realization.Finite.BridgeNormalizedInverse
public import SteklovLean.Realization.Finite.BridgeTangentInverse

@[expose] public section

noncomputable section
open Filter Set Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesHalfCylinder MazetMendesLocalThickening
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionInducedMetric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
local notation "X" => reading (Real.arccos c)
local notation "x₀" => extChartAt (𝓡∂ 2) p p
open MazetMendesParametrization MazetMendesProfiles

theorem time_dot (α u θ v w : ℝ) :
    inner ℝ (timeVector α u θ) (position α v w) =
      radialVelocity α u * radius α v * Real.cos (w-θ) +
      scale α * MazetMendesProfiles.height α v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    timeVector, timeCoordinates, position, coordinates, Real.cos_sub]
  ring

theorem angle_dot (α u θ v w : ℝ) :
    inner ℝ (angleVector α u θ) (position α v w) =
      radius α u * radius α v * Real.sin (w-θ) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    angleVector, angleCoordinates, position, coordinates, Real.sin_sub]
  ring

def increment (z : ℝ × ℝ) : Model2 := WithLp.toLp 2 ![z.1,z.2]

include hc hc1 in
theorem projection_formula (z : ℝ × ℝ) :
    tangentProjection c p (x₀ + increment z) =
      annulusRadius c p.1 • normalized (Real.tanh p.1,z) := by
  let α := Real.arccos c
  let t : ℝ := p.1
  let u := x₀ 0
  let θ := x₀ 1
  have hu : u + Real.artanh c = t := sub_add_cancel _ _
  have hr : radius α u = annulusRadius c t := annulus_radius_extChart c hc hc1 p
  have hv : radialVelocity α u = neckScale c * Real.sinh t := by
    rw [← hu]; exact (annulusVelocity_shift hc hc1 u).symm
  have hR : radius α (u+z.1) = annulusRadius c t *
      (Real.cosh z.1 + Real.tanh t * Real.sinh z.1) := by
    unfold α
    rw [← annulusRadius_shift hc hc1, show u + z.1 + Real.artanh c = t + z.1 by linarith]
    unfold annulusRadius
    rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
  have hH : MazetMendesProfiles.height α (u+z.1) =
      MazetMendesProfiles.height α u + scale α * z.1 := by
    unfold MazetMendesProfiles.height scale
    ring
  have ha : horizontalAxis c p 0 = (radius α u)⁻¹ • timeVector α u θ := by
    unfold horizontalAxis reading
    rw [MazetMendesManifoldDifferential.reading_fderiv]
    simp [annulusCurvatureFrame,
      α,u,θ]
  have hb : horizontalAxis c p 1 = (radius α u)⁻¹ • angleVector α u θ := by
    unfold horizontalAxis reading
    rw [MazetMendesManifoldDifferential.reading_fderiv]
    simp [annulusCurvatureFrame,
      α,u,θ]
  have hx : X (x₀ + increment z) = position α (u+z.1) (θ+z.2) := rfl
  have hy : X x₀ = position α u θ := rfl
  have hp := (annulusRadius_pos hc hc1 t).ne'
  have hs : scale α = neckScale c := (neckScale_eq_inherited hc hc1).symm
  unfold tangentProjection
  rw [ha,hb,hx,hy,real_inner_smul_left,real_inner_smul_left,inner_sub_right,
    inner_sub_right,time_dot,time_dot,angle_dot,angle_dot,add_sub_cancel_left,
    sub_self, Real.cos_zero, Real.sin_zero,hR,hH,hv,hr,hs]
  change _ = annulusRadius c t • normalized (Real.tanh t,z)
  apply Prod.ext
  · simp only [Prod.smul_fst, smul_eq_mul, normalized]
    have hpos := (neckScale_pos hc hc1).ne'
    unfold annulusRadius
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
    linear_combination -neckScale c * z.1 * Real.cosh_sq_sub_sinh_sq t
  · simp only [Prod.smul_snd, smul_eq_mul, normalized]
    field_simp
    ring


end SteklovLean.Realization.Finite.BridgeScale


