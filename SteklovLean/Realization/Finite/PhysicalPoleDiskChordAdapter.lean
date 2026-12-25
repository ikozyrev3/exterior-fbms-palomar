module

public import SteklovLean.Realization.Finite.AnnulusCylinder
public import SteklovLean.Realization.Finite.CylinderNativeTests
public import SteklovLean.Realization.Finite.CylinderPoleChordGeometry
public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder
public import SteklovLean.Realization.Finite.PhysicalRadiusUniformLocal

@[expose] public section

/-! A quantitative bridge from the article's physical pole disks on the
original annulus to the native cylinder separation used by the Green-field
estimates. -/

noncomputable section
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
namespace SteklovLean.Realization.Finite

/-- The article's projected physical pole radius between two actual points of
the annulus cylinder, evaluated in the canonical lift of their angular
difference. -/
def annulusPhysicalPoleRadiusBetween {c : ℝ} (p q : HalfCylinder (Real.artanh c)) : ℝ :=
  annulusPhysicalPoleRadius c p.1 (Real.Angle.toReal (p.2 : Real.Angle))
    (cylinderPoleCoordinates p q)

/-- The canonical lift in `cylinderPoleCoordinates` represents the actual
target point of the annulus, including when its angle crosses the quotient
cut. -/
theorem annulusCylinderPosition_eq_canonical_lift {c : ℝ}
    (p q : HalfCylinder (Real.artanh c)) :
    annulusCylinderPosition c q = annulusPosition c q.1
      (Real.Angle.toReal (p.2 : Real.Angle) + (cylinderPoleCoordinates p q).2) := by
  have hdiff :
      (((cylinderPoleCoordinates p q).2 : ℝ) : AddCircle (2 * Real.pi)) = q.2 - p.2 := by
    exact Real.Angle.coe_toReal _
  have hangle : p.2 + ((cylinderPoleCoordinates p q).2 : AddCircle (2 * Real.pi)) = q.2 := by
    rw [hdiff]
    abel
  have hsum :
      ((Real.Angle.toReal (p.2 : Real.Angle) +
        (cylinderPoleCoordinates p q).2 : ℝ) : AddCircle (2 * Real.pi)) =
        p.2 + ((cylinderPoleCoordinates p q).2 : AddCircle (2 * Real.pi)) :=
    circle_toReal_add_coe p.2 (cylinderPoleCoordinates p q).2
  have hpair : q =
      (q.1, ((Real.Angle.toReal (p.2 : Real.Angle) +
        (cylinderPoleCoordinates p q).2 : ℝ) : AddCircle (2 * Real.pi))) := by
    apply Prod.ext
    · rfl
    · exact hangle.symm.trans hsum.symm
  calc
    annulusCylinderPosition c q =
        annulusCylinderPosition c
          (q.1, ((Real.Angle.toReal (p.2 : Real.Angle) +
            (cylinderPoleCoordinates p q).2 : ℝ) : AddCircle (2 * Real.pi))) :=
      congrArg (annulusCylinderPosition c) hpair
    _ = annulusPosition c q.1
        (Real.Angle.toReal (p.2 : Real.Angle) + (cylinderPoleCoordinates p q).2) :=
      annulusCylinderPosition_coe c q.1 _

/-- The between-points radius is exactly the orthogonal projection of the
actual annulus displacement to the actual tangent plane at the source. -/
theorem annulusPhysicalPoleRadiusBetween_eq_actual_projection {c : ℝ}
    (p q : HalfCylinder (Real.artanh c)) :
    annulusPhysicalPoleRadiusBetween p q =
      ‖physicalRadiusProjection c p.1 (Real.Angle.toReal (p.2 : Real.Angle))
        (annulusCylinderPosition c q - annulusCylinderPosition c p)‖ := by
  rw [annulusPhysicalPoleRadiusBetween]
  unfold annulusPhysicalPoleRadius
  rw [annulusCylinderPosition_eq_canonical_lift p q,
    annulusCylinderPosition_eq_canonical_lift p p]
  have hrad : (p.1 : ℝ) + (cylinderPoleCoordinates p q).1 = (q.1 : ℝ) := by
    dsimp [cylinderPoleCoordinates]
    ring
  rw [hrad, cylinderPoleCoordinates_self]
  simp

/-- One source-independent chart radius converts every physical pole disk to
a lower bound for the true radial-plus-circle-chord separation. The
alternative `δ/3` handles points outside the chart neighborhood; inside it,
the actual tangent-projected radius is at most three local scales times the
flat-cylinder radius. -/
theorem exists_uniform_cylinderPoleChordSeparation_ge_min_of_physical_pole_radius :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ {c : ℝ} (_hc : 0 < c) (_hc1 : c < 1)
        (p q : HalfCylinder (Real.artanh c)) (ρ : ℝ),
        0 ≤ ρ → ρ ≤ annulusPhysicalPoleRadiusBetween p q →
        0 < annulusRadius c p.1 ∧
          min (δ / 3) (ρ / (9 * annulusRadius c p.1)) ≤
            cylinderPoleChordSeparation p q := by
  obtain ⟨δ, hδ, hδhalf, hlocal⟩ :=
    exists_uniform_physicalRadiusNormalizedCoordinates_norm_bounds
  refine ⟨δ, hδ, hδhalf, ?_⟩
  intro c _hc _hc1 p q ρ hρ hdisk
  let h := cylinderPoleCoordinates p q
  have hflat : cylinderFlatPoleRadius p q = physicalRadiusFlatDisplacement h := by
    simp [cylinderFlatPoleRadius, physicalRadiusFlatDisplacement, h]
  have hflatSep := cylinderPoleChordSeparation_ge_flatRadius_div_three p q
  have hnormflat := physicalRadiusFlatDisplacement_norm_bounds h
  have hscale_pos : 0 < annulusRadius c p.1 := annulusRadius_pos _hc _hc1 (p.1 : ℝ)
  refine ⟨hscale_pos, ?_⟩
  by_cases hsmall : physicalRadiusFlatDisplacement h < δ
  · have hh : ‖h‖ < δ := lt_of_le_of_lt hnormflat.1 hsmall
    have hcoords := hlocal p.1 h hh
    have hradius : annulusPhysicalPoleRadiusBetween p q ≤
        3 * annulusRadius c p.1 * physicalRadiusFlatDisplacement h := by
      rw [annulusPhysicalPoleRadiusBetween,
        annulusPhysicalPoleRadius_eq_normalized _hc _hc1]
      have hprojected := physicalRadiusFlatDisplacement_norm_bounds
        (physicalRadiusNormalizedCoordinates p.1 h)
      have hdisp : physicalRadiusFlatDisplacement (physicalRadiusNormalizedCoordinates p.1 h) ≤
          3 * physicalRadiusFlatDisplacement h := by
        calc
          _ ≤ 2 * ‖physicalRadiusNormalizedCoordinates p.1 h‖ := hprojected.2
          _ ≤ 3 * ‖h‖ := by nlinarith [hcoords.2]
          _ ≤ 3 * physicalRadiusFlatDisplacement h :=
            mul_le_mul_of_nonneg_left hnormflat.1 (by norm_num)
      calc
        _ = annulusRadius c p.1 *
            physicalRadiusFlatDisplacement (physicalRadiusNormalizedCoordinates p.1 h) := rfl
        _ ≤ annulusRadius c p.1 *
            (3 * physicalRadiusFlatDisplacement h) :=
          mul_le_mul_of_nonneg_left hdisp (annulusRadius_pos _hc _hc1 (p.1 : ℝ)).le
        _ = 3 * annulusRadius c p.1 * physicalRadiusFlatDisplacement h := by ring
    have hchord :
        3 * annulusRadius c p.1 * physicalRadiusFlatDisplacement h ≤
          9 * annulusRadius c p.1 * cylinderPoleChordSeparation p q := by
      rw [hflat] at hflatSep
      have hflatSep' : physicalRadiusFlatDisplacement h ≤
          3 * cylinderPoleChordSeparation p q := by linarith
      calc
        3 * annulusRadius c p.1 * physicalRadiusFlatDisplacement h =
            (3 * annulusRadius c p.1) * physicalRadiusFlatDisplacement h := by ring
        _ ≤ (3 * annulusRadius c p.1) *
            (3 * cylinderPoleChordSeparation p q) :=
          mul_le_mul_of_nonneg_left hflatSep'
            (mul_nonneg (by norm_num) hscale_pos.le)
        _ = 9 * annulusRadius c p.1 * cylinderPoleChordSeparation p q := by ring
    have hscaled : ρ / (9 * annulusRadius c p.1) ≤
        cylinderPoleChordSeparation p q := by
      apply (div_le_iff₀ (mul_pos (by norm_num) hscale_pos)).2
      calc
        ρ ≤ annulusPhysicalPoleRadiusBetween p q := hdisk
        _ ≤ 3 * annulusRadius c p.1 * physicalRadiusFlatDisplacement h := hradius
        _ ≤ 9 * annulusRadius c p.1 * cylinderPoleChordSeparation p q := hchord
        _ = cylinderPoleChordSeparation p q * (9 * annulusRadius c p.1) := by ring
    exact (min_le_right _ _).trans hscaled
  · have hδflat : δ ≤ physicalRadiusFlatDisplacement h := le_of_not_gt hsmall
    have hfar : δ / 3 ≤ cylinderPoleChordSeparation p q := by
      rw [hflat] at hflatSep
      exact (div_le_div_of_nonneg_right hδflat (by norm_num)).trans hflatSep
    exact (min_le_left _ _).trans hfar


end SteklovLean.Realization.Finite


