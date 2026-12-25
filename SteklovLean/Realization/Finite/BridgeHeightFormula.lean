module

public import SteklovLean.Realization.Finite.BridgeProjectionFormula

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

def vertical (b : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 - (Real.cosh z.1 + b * Real.sinh z.1) * Real.cos z.2 + b * z.1

theorem normal_dot (α t θ v w : ℝ) :
    inner ℝ (annulusNormal t θ) (position α v w) =
      -(Real.cosh t)⁻¹ * radius α v * Real.cos (w-θ) +
      Real.tanh t * MazetMendesProfiles.height α v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    annulusNormal, position, coordinates, Real.cos_sub]
  ring

include hc hc1 in
theorem vertical_formula (z : ℝ × ℝ) :
    BridgeScale.height c p (x₀ + increment z) =
      neckScale c * vertical (Real.tanh p.1) z := by
  let α := Real.arccos c
  let t : ℝ := p.1
  let u := x₀ 0
  let θ := x₀ 1
  have hu : u + Real.artanh c = t := sub_add_cancel _ _
  have hr : radius α u = annulusRadius c t := annulus_radius_extChart c hc hc1 p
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
  have hy : X x₀ = position α u θ := rfl
  have hx : X (x₀ + increment z) = position α (u+z.1) (θ+z.2) := rfl
  have hs : scale α = neckScale c := (neckScale_eq_inherited hc hc1).symm
  unfold BridgeScale.height
  rw [annulusGeometricNormal_literal c hc hc1 p,hx,hy,inner_sub_right,
    normal_dot,normal_dot]
  change -(Real.cosh t)⁻¹ * radius α (u+z.1) * Real.cos (θ+z.2-θ) +
      Real.tanh t * MazetMendesProfiles.height α (u+z.1) -
      (-(Real.cosh t)⁻¹ * radius α u * Real.cos (θ-θ) +
      Real.tanh t * MazetMendesProfiles.height α u) = neckScale c * vertical (Real.tanh t) z
  rw [add_sub_cancel_left,sub_self,Real.cos_zero,hR,hH,hr,hs]
  unfold annulusRadius vertical
  field_simp [(Real.cosh_pos t).ne']
  ring

theorem vertical_flat (b : ℝ) : fderiv ℝ (vertical b) 0 = 0 := by
  have hu : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have hv : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have hr := hu.cosh.add (hu.sinh.const_mul b)
  have hd := ((hr.mul hv.cos).const_sub 1).add (hu.const_mul b)
  apply hd.fderiv.trans
  ext <;> simp

end SteklovLean.Realization.Finite.BridgeScale


