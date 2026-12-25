module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Realization.Finite.BridgeProjectionSmoothInverse

@[expose] public section

noncomputable section
open Set Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- The inverse tangent chart constructs a unique point of the original
half-cylinder, provided the native coordinate ball stays above its boundary.
Its projected coordinates and ambient projected radius are exact. -/
theorem cylinder_tangent_chart_unique :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℝ), 0 < c → c < 1 → ∀ (p : HalfCylinder (Real.artanh c)) (r : ℝ),
      0 < r → r ≤ δ → r < (p.1 : ℝ)-Real.artanh c →
      let S : Set (ℝ × ℝ) := Metric.ball 0 r
      let U : Set (ℝ × ℝ) := Metric.ball 0 (r/4)
      let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) S
      ∀ y ∈ U, ∃! q : HalfCylinder (Real.artanh c),
        ‖cylinderPoleCoordinates p q‖ < r ∧ cylinderPoleCoordinates p q = g y ∧
        physicalProjectedCoordinates p q = annulusRadius c p.1 • y ∧
        projectedRadius p q = annulusRadius c p.1 * physicalRadiusFlatDisplacement y := by
  obtain ⟨_,δ₀,_,hδ₀,hinv⟩ := physicalRadius_projection_smooth_scaled_inverse 0 (α := (1/2:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨δ₁,hδ₁,hinj⟩ := physicalProjectedCoordinates_uniform_injective
  let δ := min δ₀ (min δ₁ 1)
  refine ⟨δ,by dsimp [δ]; positivity,?_⟩
  intro c hc hc1 p r hr hrδ hmargin S U g y hy
  have hr₀ : r ≤ δ₀ := hrδ.trans (min_le_left _ _)
  have hr₁ : r ≤ δ₁ := hrδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrone : r ≤ 1 := hrδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg := (hinv p.1 r hr hr₀).1 y hy
  have hgn : ‖g y‖ < r := by simpa [S,Metric.mem_ball,dist_zero_right] using hg.1
  have hfirst : |(g y).1| ≤ ‖g y‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (g y)
  have hsecond : |(g y).2| ≤ ‖g y‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (g y)
  have hheight : Real.artanh c ≤ (p.1 : ℝ)+(g y).1 := by
    have hh := abs_le.mp hfirst
    linarith
  have hangle : |(g y).2| < Real.pi := by
    have hpi := Real.pi_gt_three
    linarith
  let q : HalfCylinder (Real.artanh c) := (⟨(p.1 : ℝ)+(g y).1,hheight⟩,p.2+((g y).2 : AddCircle (2*Real.pi)))
  have hcoord : cylinderPoleCoordinates p q = g y := by
    apply Prod.ext
    · simp [cylinderPoleCoordinates,q]
    · have ha := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hangle).1,(abs_lt.mp hangle).2.le⟩
      simp only [cylinderPoleCoordinates,q,add_sub_cancel_left]
      change Real.Angle.toReal (((g y).2 : ℝ) : Real.Angle) = (g y).2
      exact ha
  have hproj : physicalProjectedCoordinates p q = annulusRadius c p.1 • y := by
    unfold physicalProjectedCoordinates
    rw [hcoord]
    rw [hg.2.1]
  have hrad : projectedRadius p q = annulusRadius c p.1*physicalRadiusFlatDisplacement y := by
    unfold projectedRadius
    rw [hcoord]
    have hsq := annulusPhysicalPoleRadius_sq_normalized hc hc1 p.1 (Real.Angle.toReal p.2) (g y)
    rw [hg.2.1,← physicalRadiusFlatDisplacement_sq] at hsq
    have hnon : 0 ≤ annulusPhysicalPoleRadius c p.1 (Real.Angle.toReal p.2) (g y) := norm_nonneg _
    have ha : 0 < annulusRadius c p.1 := annulusRadius_pos hc hc1 p.1
    have hf : 0 ≤ physicalRadiusFlatDisplacement y := physicalRadiusFlatDisplacement_nonneg y
    nlinarith [mul_nonneg ha.le hf]
  refine ⟨q,⟨by rw [hcoord]; exact hgn,hcoord,hproj,hrad⟩,?_⟩
  intro q' hq'
  apply hinj hc hc1 p
  · exact hq'.1.le.trans hr₁
  · have hqnorm : ‖cylinderPoleCoordinates p q‖ ≤ r := by rw [hcoord]; exact hgn.le
    exact hqnorm.trans hr₁
  · exact hq'.2.2.1.trans hproj.symm

end SteklovLean.Realization.Finite.BridgeScale


