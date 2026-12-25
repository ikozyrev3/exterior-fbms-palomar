module

public import SteklovLean.Realization.Finite.BridgePhysicalGradient

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- The normalized pair is the coefficient pair of the actual projected
ambient displacement in the two conformal tangent vectors. -/
theorem tangent_projection_normalized {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t θ : ℝ) (h : ℝ × ℝ) :
    let Z := annulusPosition c (t+h.1) (θ+h.2) - annulusPosition c t θ
    let V := physicalRadiusNormalizedCoordinates t h
    physicalRadiusProjection c t θ Z =
      V.1 • annulusTimeVector c t θ + V.2 • annulusAngleVector c t θ := by
  intro Z V
  have hr : annulusRadius c t ≠ 0 := (annulusRadius_pos hc hc1 t).ne'
  have ht : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hT : inner ℝ Z (annulusTimeVector c t θ) = annulusRadius c t^2 * V.1 := by
    unfold Z V
    rw [annulusDisplacement_inner_time]
    unfold physicalRadiusNormalizedCoordinates annulusRadius
    dsimp only
    rw [Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hA : inner ℝ Z (annulusAngleVector c t θ) = annulusRadius c t^2 * V.2 := by
    unfold Z V
    rw [annulusDisplacement_inner_angle]
    unfold physicalRadiusNormalizedCoordinates annulusRadius
    dsimp only
    rw [Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [physicalRadiusProjection_eq hc hc1,hT,hA,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)]

/-- The physical coordinate pair multiplies the unit tangent vectors. -/
theorem tangent_projection_physical {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p q : HalfCylinder (Real.artanh c)) :
    let θ := Real.Angle.toReal p.2
    let h := cylinderPoleCoordinates p q
    let Z := annulusPosition c (p.1+h.1) (θ+h.2) - annulusPosition c p.1 θ
    let X := physicalProjectedCoordinates p q
    physicalRadiusProjection c p.1 θ Z =
      X.1 • ((annulusRadius c p.1)⁻¹ • annulusTimeVector c p.1 θ) +
      X.2 • ((annulusRadius c p.1)⁻¹ • annulusAngleVector c p.1 θ) := by
  intro θ h Z X
  have hr := (annulusRadius_pos hc hc1 p.1).ne'
  rw [tangent_projection_normalized hc hc1]
  unfold X physicalProjectedCoordinates
  change _ = (annulusRadius c p.1*(physicalRadiusNormalizedCoordinates p.1 h).1) • _ +
    (annulusRadius c p.1*(physicalRadiusNormalizedCoordinates p.1 h).2) • _
  rw [smul_smul,smul_smul]
  congr 1 <;> congr 1 <;> field_simp

end SteklovLean.Realization.Finite.BridgeScale


