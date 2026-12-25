module

public import SteklovLean.Realization.Finite.BridgeTangentCoordinates

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)

/-- The physical force gradient in the actual ambient tangent plane. -/
def physicalForceGradient (c t θ a fr fa : ℝ) : Ambient :=
  (a*fr/(annulusRadius c t)^2) • annulusTimeVector c t θ +
  (a*fa/(annulusRadius c t)^2) • annulusAngleVector c t θ


theorem physical_force_gradient_pairing {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p q : HalfCylinder (Real.artanh c)) (a fr fa : ℝ) :
    let θ := Real.Angle.toReal p.2
    let h := cylinderPoleCoordinates p q
    let Z := annulusPosition c (p.1+h.1) (θ+h.2) - annulusPosition c p.1 θ
    let X := physicalProjectedCoordinates p q
    inner ℝ (physicalForceGradient c p.1 θ a fr fa)
      (physicalRadiusProjection c p.1 θ Z) =
      (a/annulusRadius c p.1*fr)*X.1 + (a/annulusRadius c p.1*fa)*X.2 := by
  intro θ h Z X
  rw [tangent_projection_physical hc hc1]
  unfold physicalForceGradient
  dsimp only [θ, X] at *
  have hr : annulusRadius c p.1 ≠ 0 := (annulusRadius_pos hc hc1 p.1).ne'
  have hAT : inner ℝ (annulusAngleVector c p.1 θ) (annulusTimeVector c p.1 θ) = 0 := by
    rw [real_inner_comm]
    exact annulus_metric_orthogonal hc hc1 _ _
  dsimp only [θ] at hAT
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    annulus_time_metric hc hc1,annulus_angle_metric hc hc1,annulus_metric_orthogonal hc hc1,hAT]
  field_simp
  ring


end SteklovLean.Realization.Finite.BridgeScale


