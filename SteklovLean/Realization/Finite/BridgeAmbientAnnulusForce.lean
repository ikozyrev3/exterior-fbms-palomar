module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Topology.ContinuousMap.Units
public import SteklovLean.Realization.Finite.BridgeAmbientGradient

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)

/-- The literal ambient force paired with the actual orthogonal projection
is the force acting on the normalized projection coordinates. -/
theorem physical_force_pairing_native_displacement {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : HalfCylinder (Real.artanh c)) (a fr fa : ℝ) (v : ℝ × ℝ)
    (ht : Real.artanh c ≤ (p.1 : ℝ)+v.1) (hθ : -Real.pi < v.2 ∧ v.2 ≤ Real.pi) :
    let θ := Real.Angle.toReal p.2
    let Z := annulusPosition c ((p.1 : ℝ)+v.1) (θ+v.2)-annulusPosition c p.1 θ
    inner ℝ (physicalForceGradient c p.1 θ a fr fa) (physicalRadiusProjection c p.1 θ Z) =
      a*(fr*(physicalRadiusNormalizedCoordinates p.1 v).1+fa*(physicalRadiusNormalizedCoordinates p.1 v).2) := by
  intro θ Z
  let q : HalfCylinder (Real.artanh c) := (⟨(p.1 : ℝ)+v.1,ht⟩,p.2+(v.2 : AddCircle (2*Real.pi)))
  have hcoords : cylinderPoleCoordinates p q = v := by
    apply Prod.ext
    · change (p.1 : ℝ)+v.1-p.1 = v.1
      ring
    · change Real.Angle.toReal ((p.2+(v.2 : AddCircle (2*Real.pi)))-p.2) = v.2
      rw [add_sub_cancel_left]
      exact Real.Angle.toReal_coe_eq_self_iff.mpr hθ
  have hh := physical_force_gradient_pairing hc hc1 p q a fr fa
  dsimp only at hh
  rw [hcoords] at hh
  unfold physicalProjectedCoordinates at hh
  rw [hcoords] at hh
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh
  have hr : annulusRadius c p.1 ≠ 0 := (annulusRadius_pos hc hc1 p.1).ne'
  change inner ℝ (physicalForceGradient c p.1 θ a fr fa) (physicalRadiusProjection c p.1 θ Z) = _
  calc
    _ = (a/annulusRadius c p.1*fr)*(annulusRadius c p.1*(physicalRadiusNormalizedCoordinates p.1 v).1) +
      (a/annulusRadius c p.1*fa)*(annulusRadius c p.1*(physicalRadiusNormalizedCoordinates p.1 v).2) := hh
    _ = _ := by field_simp


end SteklovLean.Realization.Finite.BridgeScale


