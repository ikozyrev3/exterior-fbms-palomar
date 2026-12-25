module

public import SteklovLean.MazetMendesEmbedding
public import SteklovLean.Realization.Finite.AnnulusMetric

@[expose] public section

/-! The article's circle carrier and exact global coordinate conversion.
Source: def:annulus and lem:annulus, lines 337–365. -/
noncomputable section
open Manifold
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)

/-- Translate the closed radial half-line without changing its boundary. -/
def radialShift (c : ℝ) : Set.Ici (Real.artanh c) ≃ₜ Set.Ici (0 : ℝ) where
  toFun t := ⟨t.1 - Real.artanh c, Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp t.2))⟩
  invFun u := ⟨u.1 + Real.artanh c, Set.mem_Ici.mpr (le_add_of_nonneg_left (Set.mem_Ici.mp u.2))⟩
  left_inv t := by
    apply Subtype.ext
    change ((t : ℝ) - Real.artanh c) + Real.artanh c = (t : ℝ)
    ring
  right_inv u := by
    apply Subtype.ext
    change ((u : ℝ) + Real.artanh c) - Real.artanh c = (u : ℝ)
    ring
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _

/-- The angular variable is AddCircle (2*pi), not its real cover. -/
def annulusCylinderShift (c : ℝ) : HalfCylinder (Real.artanh c) ≃ₜ HalfCylinder 0 :=
  (radialShift c).prodCongr (Homeomorph.refl _)

/-- Literal article position on [artanh c,infinity) times the circle. -/
def annulusCylinderPosition (c : ℝ) (q : HalfCylinder (Real.artanh c)) : Ambient :=
  WithLp.toLp 2 ![annulusRadius c q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).re,
    annulusRadius c q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).im,
    annulusHeight c q.1]

/-- Agreement with the real-angle formula proves exact descent. -/
theorem annulusCylinderPosition_coe (c : ℝ) (t : Set.Ici (Real.artanh c)) (θ : ℝ) :
    annulusCylinderPosition c (t, (θ : AddCircle (2 * Real.pi))) =
      annulusPosition c t θ := by
  unfold annulusCylinderPosition annulusPosition annulusCoordinates
  rw [AddCircle.homeomorphCircle'_apply_mk]
  simp [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem annulusCylinderPosition_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) :
    annulusCylinderPosition c q =
      MazetMendesHalfCylinder.exteriorPosition (Real.arccos c) (annulusCylinderShift c q) := by
  have hr := annulusRadius_shift hc hc1 ((q.1 : ℝ) - Real.artanh c)
  have hz := annulusHeight_shift hc hc1 ((q.1 : ℝ) - Real.artanh c)
  simp only [sub_add_cancel] at hr hz
  change WithLp.toLp 2 ![_, _, _] = WithLp.toLp 2 ![_, _, _]
  change WithLp.toLp 2 ![annulusRadius c q.1 * _, annulusRadius c q.1 * _, annulusHeight c q.1] =
    WithLp.toLp 2 ![MazetMendesProfiles.radius (Real.arccos c) ((q.1 : ℝ) - Real.artanh c) * _,
      MazetMendesProfiles.radius (Real.arccos c) ((q.1 : ℝ) - Real.artanh c) * _,
      MazetMendesProfiles.height (Real.arccos c) ((q.1 : ℝ) - Real.artanh c)]
  rw [hr, hz]
  rfl

theorem annulusCylinderPosition_eq_comp {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    annulusCylinderPosition c =
      MazetMendesHalfCylinder.exteriorPosition (Real.arccos c) ∘ annulusCylinderShift c :=
  funext (annulusCylinderPosition_shift hc hc1)


theorem annulusCylinderPosition_isClosedEmbedding {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Topology.IsClosedEmbedding (annulusCylinderPosition c) := by
  rw [annulusCylinderPosition_eq_comp hc hc1]
  exact (MazetMendesEmbedding.isClosedEmbedding (Real.arccos_nonneg c)
    (Real.arccos_lt_pi_div_two.mpr hc)).comp (annulusCylinderShift c).isClosedEmbedding

theorem annulusCylinderPosition_exterior {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) : 1 ≤ ‖annulusCylinderPosition c q‖ := by
  rw [annulusCylinderPosition_shift hc hc1]
  exact MazetMendesExteriorLocus.exterior (Real.arccos_nonneg c)
    (Real.arccos_lt_pi_div_two.mpr hc) _

/-- The exact initial circle is the whole preimage of the unit sphere. -/
theorem annulusCylinderPosition_sphere_iff {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) :
    ‖annulusCylinderPosition c q‖ = 1 ↔ (q.1 : ℝ) = Real.artanh c := by
  rw [annulusCylinderPosition_shift hc hc1,
    MazetMendesExteriorLocus.sphere_preimage_iff_boundary
      (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc)]
  change (𝓡∂ 2).IsBoundaryPoint (annulusCylinderShift c q) ↔ _
  rw [FraserSargentHalfCylinderCharts.isBoundaryPoint_iff]
  change (q.1 : ℝ) - Real.artanh c = 0 ↔ _
  exact sub_eq_zero


end SteklovLean.Realization.Finite


