module

public import SteklovLean.Realization.Analytic.ExteriorRadialClamp
public import SteklovLean.Realization.Analytic.HalfExteriorPush

@[expose] public section

/-! Explicit factor-four Lipschitz retraction from C onto the CLOSED
right-half exterior. Its constant is uniform in the positive radius. -/
noncomputable section
namespace Steklov.Realization.Analytic

def halfClosedExterior (R : ℝ) : Set ℂ := {z | 0≤z.re ∧ R≤‖z‖}

def halfExteriorRetraction (R : ℝ) (z : ℂ) : ℂ :=
  exteriorRadialClamp R (halfExteriorPush R z)

theorem halfExteriorRetraction_re_nonneg (R : ℝ) (z : ℂ) :
    0≤(halfExteriorRetraction R z).re := by
  unfold halfExteriorRetraction exteriorRadialClamp
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg ((by norm_num : (0 : ℝ)≤1).trans (le_max_left _ _)) (halfExteriorPush_re_nonneg R z)

theorem halfExteriorRetraction_norm_ge {R : ℝ} (hR : 0<R) (z : ℂ) :
    R≤‖halfExteriorRetraction R z‖ := by
  have hn : 0<‖halfExteriorPush R z‖ := by linarith only [hR,halfExteriorPush_norm_floor R z]
  rw [halfExteriorRetraction,exteriorRadialClamp_norm hn]
  exact le_max_right _ _

theorem halfExteriorRetraction_eq_fold {R : ℝ} (hR : 0<R) {z : ℂ} (hz : R≤‖z‖) :
    halfExteriorRetraction R z=halfExteriorFold z := by
  rw [halfExteriorRetraction,halfExteriorPush_eq_fold hz]
  exact exteriorRadialClamp_eq hR (by simpa only [halfExteriorFold_norm] using hz)

theorem halfExteriorRetraction_eq {R : ℝ} (hR : 0<R) {z : ℂ} (hz : z∈halfClosedExterior R) :
    halfExteriorRetraction R z=z :=
  (halfExteriorRetraction_eq_fold hR hz.2).trans (halfExteriorFold_eq hz.1)

theorem halfExteriorRetraction_lipschitz {R : ℝ} (hR : 0<R) :
    LipschitzWith 4 (halfExteriorRetraction R) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  have hr := exteriorRadialClamp_dist_le hR (halfExteriorPush_norm_floor R z) (halfExteriorPush_norm_floor R w)
  have hp := (halfExteriorPush_lipschitz R).dist_le_mul z w
  simp only [dist_eq_norm,NNReal.coe_ofNat] at hp
  change ‖exteriorRadialClamp R (halfExteriorPush R z)-exteriorRadialClamp R (halfExteriorPush R w)‖≤_
  linarith only [hr,hp]

def halfExteriorRetractionMap {R : ℝ} (hR : 0<R) : C(ℂ,halfClosedExterior R) :=
  ⟨fun z => ⟨halfExteriorRetraction R z,halfExteriorRetraction_re_nonneg R z,halfExteriorRetraction_norm_ge hR z⟩,
    (halfExteriorRetraction_lipschitz hR).continuous.subtype_mk _⟩

theorem halfExteriorRetractionMap_lipschitz {R : ℝ} (hR : 0<R) :
    LipschitzWith 4 (halfExteriorRetractionMap hR) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (halfExteriorRetraction R z) (halfExteriorRetraction R w)≤_
  exact (halfExteriorRetraction_lipschitz hR).dist_le_mul z w

theorem halfExteriorRetractionMap_on_exterior {R : ℝ} (hR : 0<R) (z : halfClosedExterior R) :
    halfExteriorRetractionMap hR z.val=z := by
  apply Subtype.ext
  exact halfExteriorRetraction_eq hR z.property

end Steklov.Realization.Analytic
